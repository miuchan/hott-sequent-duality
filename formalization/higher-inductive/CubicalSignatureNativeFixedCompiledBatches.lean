import CubicalSignatureNativeFixedCompiledCells
import CubicalSignatureNativePrefixFiniteCellAttachments

namespace NatCubical.Glue.Sections.SignatureNativeFixedCompiledBatches

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeFixedCompiledCells (FixedRule Seeded SeedMaps)
open SignatureNativePrefixFiniteCellAttachments (coproduct insert route)
open SignatureNativeRecursiveAlgebraMapSpaces (constantCube)
open SignatureNativeGuardRelativeAlgebraMaps (pre)
open SignatureNativePrefixRelativeMapSpaces (Space)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y z

noncomputable section

variable {A : Context.{u}} {I : Type (u+1)} {S : Object A}

def sum (parts : I → Object A) : Object A :=
  ⟨coproduct fun i => (parts i).total, route fun i => (parts i).project⟩

def inject (parts : I → Object A) (i : I) : Move (parts i) (sum parts) :=
  ⟨insert (fun i => (parts i).total) i, rfl⟩

def dispatch {parts : I → Object A} {T : Object A} (maps : ∀ i, Move (parts i) T) :
    Move (sum parts) T :=
  ⟨route fun i => (maps i).val, Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.2) (maps point.1).property⟩

theorem dispatch_reads {parts : I → Object A} {T : Object A} (maps : ∀ i, Move (parts i) T) (i : I) :
    (inject parts i).thenDo (dispatch maps) = maps i := rfl

theorem sum_ext {parts : I → Object A} {T : Object A} {first next : Move (sum parts) T}
    (same : ∀ i, (inject parts i).thenDo first = (inject parts i).thenDo next) : first = next :=
  Subtype.ext (Map.equal_of_apply_eq fun point =>
    congrArg (fun (move : Move (parts point.1) T) => move.val.apply point.2) (same point.1))

variable (rules : I → FixedRule S)

abbrev inputs := sum (fun i => (rules i).input)
abbrev guards := sum (fun i => (rules i).guard)

def includeAll : Move (guards rules) (inputs rules) :=
  dispatch fun i => (rules i).includeGuard.thenDo (inject (fun j => (rules j).input) i)

/-- One fixed guarded operation on the coproduct of the actual labelled
    arities, with every boundary evaluated on the common original seed. -/
def joint : FixedRule S where
  input := inputs rules
  guard := guards rules
  includeGuard := includeAll rules
  originalBoundary := dispatch fun i => (rules i).originalBoundary
  mono := by
    rintro d ⟨i, first⟩ ⟨j, next⟩ same
    change (⟨i, (rules i).includeGuard.val.apply first⟩ : (inputs rules).total.At d) =
      ⟨j, (rules j).includeGuard.val.apply next⟩ at same
    have sameLabel := (Sigma.mk.inj same).1
    subst j
    exact congrArg (Sigma.mk i) ((rules i).mono d (eq_of_heq (Sigma.mk.inj same).2))

abbrev Algebra := SignatureNativeFixedCompiledCells.Algebra (joint rules)

def operation (X : Algebra rules) (i : I) : Move (rules i).input X.old.carrier :=
  (inject (fun j => (rules j).input) i).thenDo X.operation

theorem operation_guard (X : Algebra rules) (i : I) :
    (rules i).includeGuard.thenDo (operation rules X i) = (rules i).originalBoundary.thenDo X.old.seed :=
  congrArg ((inject (fun j => (rules j).guard) i).thenDo) X.agrees

/-- Independent labelled operations give precisely the joint algebra
    when every original boundary lies in the same seeded carrier. -/
def ofOperations (X : Seeded S) (ops : ∀ i, Move (rules i).input X.carrier)
    (agrees : ∀ i, (rules i).includeGuard.thenDo (ops i) = (rules i).originalBoundary.thenDo X.seed) :
    Algebra rules :=
  ⟨X, dispatch ops, sum_ext agrees⟩

theorem ofOperations_reads (X : Seeded S) (ops : ∀ i, Move (rules i).input X.carrier)
    (agrees : ∀ i, (rules i).includeGuard.thenDo (ops i) = (rules i).originalBoundary.thenDo X.seed) (i : I) :
    operation rules (ofOperations rules X ops agrees) i = ops i := rfl

abbrev free (X : Seeded S) := SignatureNativeFixedCompiledCells.free (joint rules) X
abbrev seedLeg (X : Seeded S) := SignatureNativeFixedCompiledCells.unit (joint rules) X
abbrev cellLeg (X : Seeded S) (i : I) := operation rules (free rules X) i

theorem seed_mono (X : Seeded S) : SignatureNativePrefixLoopPairLifting.Mono (seedLeg rules X).val :=
  SignatureNativeFixedCompiledCells.unit_mono (joint rules) X

/-- A labelled cell meets the old seed precisely on its own guard. -/
theorem seed_cell_iff (X : Seeded S) (i : I) {d : Nat} (old : X.carrier.total.At d) (added : (rules i).input.total.At d) :
    (seedLeg rules X).val.apply old = (cellLeg rules X i).val.apply added ↔
      ∃ point : (rules i).guard.total.At d, (rules i).includeGuard.val.apply point = added ∧
        ((rules i).originalBoundary.thenDo X.seed).val.apply point = old := by
  have all := SignatureNativePrefixCellAttachment.seed_cell_iff (includeAll rules).val
    (SignatureNativeFixedCompiledCells.boundary (joint rules) X).val (joint rules).mono old
      (⟨i, added⟩ : (inputs rules).total.At d)
  exact all.trans ⟨fun ⟨⟨j, point⟩, intoCell, oldRead⟩ => by
    have tag : j = i := congrArg Sigma.fst intoCell
    subst j
    exact ⟨point, eq_of_heq (Sigma.mk.inj intoCell).2, oldRead⟩,
    fun ⟨point, intoCell, oldRead⟩ => ⟨⟨i, point⟩, congrArg (Sigma.mk i) intoCell, oldRead⟩⟩

/-- The independently attached cell maps to the joint attachment over
    the common seeded carrier, preserving both of its actual legs. -/
def singleToJoint (X : Seeded S) (i : I) :
    Move (SignatureNativeFixedCompiledCells.attached (rules i) X) (free rules X).old.carrier :=
  let target : SignatureNativeFixedCompiledCells.Algebra (rules i) :=
    ⟨(free rules X).old, cellLeg rules X i, operation_guard rules (free rules X) i⟩
  (SignatureNativeFixedCompiledCells.extend (rules i) X target ⟨seedLeg rules X, rfl⟩).old.move

theorem singleToJoint_seed (X : Seeded S) (i : I) :
    (SignatureNativeFixedCompiledCells.unit (rules i) X).thenDo (singleToJoint rules X i) = seedLeg rules X := rfl

theorem singleToJoint_cell (X : Seeded S) (i : I) :
    (SignatureNativeFixedCompiledCells.operation (rules i) X).thenDo (singleToJoint rules X i) = cellLeg rules X i := rfl

section Cubes

variable (X Y : Algebra rules)

/-- Actual whole carrier cubes fixing the common seed and each labelled
    operation on every generalized probe of its original arity. -/
def LabelledMaps : Context.{u} where
  At d := {cube : (SeedMaps X.old Y.old).At d //
    ∀ i, (pre (operation rules X i)).apply cube.val = constantCube d (operation rules Y i)}
  restrict point sub := ⟨(SeedMaps X.old Y.old).restrict point.val sub, fun i =>
    ((pre (operation rules X i)).natural point.val.val sub).symm.trans
      (congrArg (fun cube => (Space (rules i).input.project Y.old.carrier.project).restrict cube sub)
        (point.property i))⟩
  identity point := Subtype.ext ((SeedMaps _ _).identity point.val)
  compose point first next := Subtype.ext ((SeedMaps _ _).compose point.val first next)
  congruent := fun {_ _} point {_ _} same => Subtype.ext ((SeedMaps _ _).congruent point.val same)

private theorem joint_cubes_iff {d : Nat} (cube : (SeedMaps X.old Y.old).At d) :
    (pre X.operation).apply cube.val = constantCube d Y.operation ↔
    ∀ i, (pre (operation rules X i)).apply cube.val = constantCube d (operation rules Y i) := by
  constructor
  · intro same i
    exact congrArg (pre (inject (fun j => (rules j).input) i)).apply same
  · intro same
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    rintro e ⟨⟨i, point⟩, clock⟩
    exact congrArg (fun (name : (Space (rules i).input.project Y.old.carrier.project).At d) =>
      name.val.apply (point, clock)) (same i)

/-- Preservation of the joint operation is precisely the original
    labelled equations with a single common seeded map cube. -/
def labelledIso : Iso (SignatureNativeFixedCompiledCells.AlgebraMaps (joint rules) X Y) (LabelledMaps rules X Y) where
  forward := ⟨fun cube => ⟨cube.val, (joint_cubes_iff rules X Y cube.val).mp cube.property⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun cube => ⟨cube.val, (joint_cubes_iff rules X Y cube.val).mpr cube.property⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- The single joint attachment is freely generated under the common
    seed, with the mapping property in every cubical degree. -/
def mappingIso (base : Seeded S) (target : Algebra rules) :
    Iso (LabelledMaps rules (free rules base) target) (SeedMaps base target.old) :=
  let labelled := labelledIso rules (free rules base) target
  let original := SignatureNativeFixedCompiledCells.freeIso (joint rules) base target
  { forward := labelled.backward.thenMap original.forward
    backward := original.backward.thenMap labelled.forward
    backward_forward := fun cube => (congrArg labelled.forward.apply
      (original.backward_forward (labelled.backward.apply cube))).trans (labelled.forward_backward cube)
    forward_backward := fun cube => (congrArg original.forward.apply
      (labelled.backward_forward (original.backward.apply cube))).trans (original.forward_backward cube) }

theorem mapping_seed (base : Seeded S) (target : Algebra rules) {d : Nat}
    (cube : (LabelledMaps rules (free rules base) target).At d) :
    ((mappingIso rules base target).forward.apply cube).val = (pre (seedLeg rules base)).apply cube.val.val := rfl

theorem mapping_cell (base : Seeded S) (target : Algebra rules) (i : I) {d : Nat}
    (cube : (SeedMaps base target.old).At d) :
    (pre (cellLeg rules base i)).apply ((mappingIso rules base target).backward.apply cube).val.val =
      constantCube d (operation rules target i) :=
  ((mappingIso rules base target).backward.apply cube).property i

end Cubes

section Orders

open SignatureNativePrefixFiniteCellAttachments (Cell Cocone Presentation successive)
open SignatureNativePrefixCellAttachment (descend descend_unique)

variable {n : Nat} (finite : Fin n → FixedRule S) (X : Seeded S)

def cells : Fin n → Cell X.carrier.total := fun i =>
  ⟨(finite i).guard.total, (finite i).input.total, (finite i).includeGuard.val,
    ((finite i).originalBoundary.thenDo X.seed).val⟩

private def result : Cocone (cells finite X) A :=
  ⟨X.carrier.project, fun i => (finite i).input.project, fun i =>
    ((finite i).originalBoundary.thenDo X.seed).property.trans (finite i).includeGuard.property.symm⟩

abbrev finiteRules (i : ULift.{u+1} (Fin n)) := finite i.down

/-- This is the actual joint quotient, viewed with one named operation
    for each original finite label. -/
def jointPresentation : Presentation (cells finite X) where
  total := (free (finiteRules finite) X).old.carrier.total
  component :=
    ⟨(seedLeg (finiteRules finite) X).val, fun i => (cellLeg (finiteRules finite) X ⟨i⟩).val,
      fun i => (congrArg Subtype.val (operation_guard (finiteRules finite) (free (finiteRules finite) X) ⟨i⟩)).symm⟩
  name data := descend (includeAll (finiteRules finite)).val
    (SignatureNativeFixedCompiledCells.boundary (joint (finiteRules finite)) X).val
    data.onSeed (route fun i => data.onCell i.down)
    (Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) (data.agrees point.1.down))
  seedRead _ := rfl
  cellRead _ _ := rfl
  unique data candidate old added := by
    apply descend_unique _ _ _ _ _ candidate old
    exact Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) (added point.1.down)

/-- The joint free carrier is the literal simultaneous pushout.
    Its comparison to the successive presentation keeps all labels. -/
def successiveIso :
    Iso (free (finiteRules finite) X).old.carrier.total (successive (cells finite X)).total :=
  Presentation.compare (jointPresentation finite X) (successive (cells finite X))

theorem successive_seed :
    (seedLeg (finiteRules finite) X).val.thenMap (successiveIso finite X).forward =
      (successive (cells finite X)).component.onSeed :=
  Presentation.compare_seed (jointPresentation finite X) (successive (cells finite X))

theorem successive_cell (i : Fin n) :
    (cellLeg (finiteRules finite) X ⟨i⟩).val.thenMap (successiveIso finite X).forward =
      (successive (cells finite X)).component.onCell i :=
  Presentation.compare_cell (jointPresentation finite X) (successive (cells finite X)) i

abbrev successiveCarrier : Object A :=
  ⟨(successive (cells finite X)).total, (successive (cells finite X)).name (result finite X)⟩

theorem successive_over :
    (successiveIso finite X).forward.thenMap (successiveCarrier finite X).project =
      (free (finiteRules finite) X).old.carrier.project :=
  Presentation.compare_over (jointPresentation finite X) (successive (cells finite X)) (result finite X)

/-- A finite order lists each original label once. -/
structure Order (n : Nat) where
  label : Fin n → Fin n
  position : Fin n → Fin n
  label_position : ∀ i, label (position i) = i
  position_label : ∀ i, position (label i) = i

variable (order : Order n)

private abbrev orderedCells := cells (fun i => finite (order.label i)) X

private def labelLeg (P : Presentation (orderedCells finite X order)) (i : Fin n) :
    Map (cells finite X i).space P.total :=
  cast (congrArg (fun j => Map (cells finite X j).space P.total) (order.label_position i))
    (P.component.onCell (order.position i))

private theorem labelLeg_reads (P : Presentation (orderedCells finite X order)) (j : Fin n) :
    labelLeg finite X order P (order.label j) = P.component.onCell j := by
  have reads {first next : Fin n} (same : first = next) :
      HEq (P.component.onCell first) (P.component.onCell next) := by
    cases same
    rfl
  exact eq_of_heq ((cast_heq _ _).trans (reads (order.position_label j)))

private def orderedCone {T : Context.{u}} (data : Cocone (cells finite X) T) :
    Cocone (orderedCells finite X order) T :=
  ⟨data.onSeed, fun i => data.onCell (order.label i), fun i => data.agrees (order.label i)⟩

/-- Take actual successive attachments in the written order, with
    their external interface indexed by the original labels. -/
def orderedPresentation : Presentation (cells finite X) :=
  let P := successive (orderedCells finite X order)
  { total := P.total
    component := ⟨P.component.onSeed, labelLeg finite X order P, by
      intro i
      obtain ⟨j, rfl⟩ : ∃ j, order.label j = i := ⟨order.position i, order.label_position i⟩
      rw [labelLeg_reads]
      exact P.component.agrees j⟩
    name data := P.name (orderedCone finite X order data)
    seedRead data := P.seedRead (orderedCone finite X order data)
    cellRead data i := by
      obtain ⟨j, rfl⟩ : ∃ j, order.label j = i := ⟨order.position i, order.label_position i⟩
      change (labelLeg finite X order P (order.label j)).thenMap (P.name (orderedCone finite X order data)) =
        data.onCell (order.label j)
      rw [labelLeg_reads]
      exact P.cellRead (orderedCone finite X order data) j
    unique data candidate seedEq cellEq := by
      apply P.unique (orderedCone finite X order data) candidate seedEq
      intro j
      have reads := cellEq (order.label j)
      change (labelLeg finite X order P (order.label j)).thenMap candidate = data.onCell (order.label j) at reads
      rw [labelLeg_reads] at reads
      exact reads }

/-- Any two successive orders are strictly isomorphic over the
    original result, retaining the seed and each named cell. -/
def reorderIso (next : Order n) :
    Iso (orderedPresentation finite X order).total (orderedPresentation finite X next).total :=
  Presentation.compare (orderedPresentation finite X order) (orderedPresentation finite X next)

theorem reorder_seed (next : Order n) :
    (orderedPresentation finite X order).component.onSeed.thenMap (reorderIso finite X order next).forward =
      (orderedPresentation finite X next).component.onSeed :=
  Presentation.compare_seed (orderedPresentation finite X order) (orderedPresentation finite X next)

theorem reorder_cell (next : Order n) (i : Fin n) :
    ((orderedPresentation finite X order).component.onCell i).thenMap (reorderIso finite X order next).forward =
      (orderedPresentation finite X next).component.onCell i :=
  Presentation.compare_cell (orderedPresentation finite X order) (orderedPresentation finite X next) i

theorem reorder_over (next : Order n) :
    (reorderIso finite X order next).forward.thenMap ((orderedPresentation finite X next).name (result finite X)) =
      (orderedPresentation finite X order).name (result finite X) :=
  Presentation.compare_over (orderedPresentation finite X order) (orderedPresentation finite X next) (result finite X)

/-- The joint attachment compares directly with any given order over
    the same named seed, cells, and result. -/
def jointToOrder :
    Iso (free (finiteRules finite) X).old.carrier.total (orderedPresentation finite X order).total :=
  Presentation.compare (jointPresentation finite X) (orderedPresentation finite X order)

theorem jointToOrder_seed :
    (seedLeg (finiteRules finite) X).val.thenMap (jointToOrder finite X order).forward =
      (orderedPresentation finite X order).component.onSeed :=
  Presentation.compare_seed (jointPresentation finite X) (orderedPresentation finite X order)

theorem jointToOrder_cell (i : Fin n) :
    (cellLeg (finiteRules finite) X ⟨i⟩).val.thenMap (jointToOrder finite X order).forward =
      (orderedPresentation finite X order).component.onCell i :=
  Presentation.compare_cell (jointPresentation finite X) (orderedPresentation finite X order) i

theorem jointToOrder_over :
    (jointToOrder finite X order).forward.thenMap ((orderedPresentation finite X order).name (result finite X)) =
      (free (finiteRules finite) X).old.carrier.project :=
  Presentation.compare_over (jointPresentation finite X) (orderedPresentation finite X order) (result finite X)

end Orders

section Compiled

open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeCompiledAttachmentTower (rawSeed rawCell rawGuard rawAttached)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (batch : I → Rule entry motion) (X : C.Obj)

/-- All rule evaluations share the selected result and actual old
    seed. Each summand uses its own original evaluated arity and guard. -/
abbrev fixedRules (i : I) := SignatureNativeFixedCompiledCells.ofCompiled (batch i) X
abbrev originalSeed := SignatureNativeFixedCompiledCells.compiledSeed (entry := entry) X
abbrev compiledFree := free (fixedRules batch X) (originalSeed (entry := entry) X)

def compileCell (i : I) : Move (rawAttached (batch i) X) (compiledFree batch X).old.carrier :=
  singleToJoint (fixedRules batch X) (originalSeed (entry := entry) X) i

theorem compileCell_seed (i : I) :
    (SignatureNativeCompiledAttachmentTower.seedLeg (batch i) X).thenDo (compileCell batch X i) =
      seedLeg (fixedRules batch X) (originalSeed (entry := entry) X) :=
  singleToJoint_seed (fixedRules batch X) (originalSeed (entry := entry) X) i

theorem compileCell_cell (i : I) :
    (SignatureNativeCompiledAttachmentTower.cellLeg (batch i) X).thenDo (compileCell batch X i) =
      cellLeg (fixedRules batch X) (originalSeed (entry := entry) X) i :=
  singleToJoint_cell (fixedRules batch X) (originalSeed (entry := entry) X) i

theorem compiled_boundary (i : I) :
    (SignatureNativeCompiledAttachmentTower.rawInclusion (batch i) X).thenDo
        (cellLeg (fixedRules batch X) (originalSeed (entry := entry) X) i) =
      (SignatureNativeCompiledAttachmentTower.rawBoundary (batch i) X).thenDo
        (seedLeg (fixedRules batch X) (originalSeed (entry := entry) X)) :=
  operation_guard (fixedRules batch X) (compiledFree batch X) i

abbrev compiledMappingIso (target : Algebra (fixedRules batch X)) :=
  mappingIso (fixedRules batch X) (originalSeed (entry := entry) X) target

end Compiled

end
end NatCubical.Glue.Sections.SignatureNativeFixedCompiledBatches
