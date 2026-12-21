import CubicalSignatureNativePrefixFiniteCellAttachments
import CubicalSignatureNativePrefixRecursiveCellAcyclic
import CubicalSignatureNativePrefixRecursiveBeforeColimit

namespace NatCubical.Glue.Sections.SignatureNativeIndexedGuardedOperations

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixFiniteCellAttachments (coproduct insert route)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature Algebra Preserves Stage)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixRecursiveCellAcyclic (WeakClass)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram)
open PrincipalMatching (DirectedStages OrdinalShape)

universe u

noncomputable section

variable {I : Type (u+1)} {A : Context.{u}}

private def tagMap {source target : I → Context.{u}} (component : ∀ i, Map (source i) (target i)) :
    Map (coproduct source) (coproduct target) where
  apply point := ⟨point.1, (component point.1).apply point.2⟩
  natural point sub := congrArg (Sigma.mk point.1) ((component point.1).natural point.2 sub)

private theorem tagMap_mono {source target : I → Context.{u}} (component : ∀ i, Map (source i) (target i))
    (mono : ∀ i, Mono (component i)) : Mono (tagMap component) := by
  rintro d ⟨i, first⟩ ⟨j, next⟩ same
  have tag : i = j := congrArg Sigma.fst same
  subst j
  exact congrArg (Sigma.mk i) (mono i d (eq_of_heq (Sigma.ext_iff.mp same).2))

abbrev joinedObject (family : I → Object A) : Object A :=
  ⟨coproduct (fun i => (family i).total), route (fun i => (family i).project)⟩

def joinedMove {source target : I → Object A} (component : ∀ i, Move (source i) (target i)) :
    Move (joinedObject source) (joinedObject target) :=
  ⟨tagMap fun i => (component i).val, Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.2) (component point.1).property⟩

/-- The arity is the tagged sum of the original, possibly recursive,
    arities at the same actual carrier. -/
def joinedFunctor (family : I → Endofunctor A) : Endofunctor A where
  obj X := joinedObject (fun i => (family i).obj X)
  map change := joinedMove fun i => (family i).map change
  map_id X := Subtype.ext (Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun move => move.val.apply point.2) ((family point.1).map_id X)))
  map_comp first next := Subtype.ext (Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun move => move.val.apply point.2) ((family point.1).map_comp first next)))

variable (operations : I → Signature A)

private def combinedBoundary (X : Object A) : Move (joinedObject (fun i => (operations i).guard.obj X)) X :=
  ⟨route (fun i => ((operations i).boundary X).val), Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.2) ((operations point.1).boundary X).property⟩

/-- A family of guarded operations acting on the same raw slice forms
    one attachment problem, with every constructor name retained. -/
def signature : Signature A where
  input := joinedFunctor (fun i => (operations i).input)
  guard := joinedFunctor (fun i => (operations i).guard)
  includeGuard X := joinedMove fun i => (operations i).includeGuard X
  boundary := combinedBoundary operations
  guard_natural change := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((operations point.1).guard_natural change))
  boundary_natural change := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.2) ((operations point.1).boundary_natural change)
  guard_mono X := tagMap_mono _ (fun i => (operations i).guard_mono X)
  input_mono change mono := tagMap_mono _ (fun i => (operations i).input_mono change mono)
  overlap change mono := by
    rintro d ⟨i, guard⟩ ⟨j, input⟩ same
    have tag : i = j := congrArg Sigma.fst same
    subst j
    obtain ⟨prior, fromGuard, fromInput⟩ := (operations i).overlap change mono guard input (eq_of_heq (Sigma.ext_iff.mp same).2)
    exact ⟨⟨i, prior⟩, congrArg (Sigma.mk i) fromGuard, congrArg (Sigma.mk i) fromInput⟩

def inputName (X : Object A) (i : I) : Move ((operations i).input.obj X) ((signature operations).input.obj X) :=
  ⟨insert (fun j => ((operations j).input.obj X).total) i, rfl⟩

def guardName (X : Object A) (i : I) : Move ((operations i).guard.obj X) ((signature operations).guard.obj X) :=
  ⟨insert (fun j => ((operations j).guard.obj X).total) i, rfl⟩

/-- An algebra on one actual carrier with its original named operations. -/
structure FamilyAlgebra where
  carrier : Object A
  operation : ∀ i, Move ((operations i).input.obj carrier) carrier
  agrees : ∀ i, ((operations i).includeGuard carrier).val.thenMap (operation i).val = ((operations i).boundary carrier).val

def FamilyAlgebra.name (family : FamilyAlgebra operations) : Algebra (signature operations) where
  carrier := family.carrier
  operation := ⟨route (fun i => (family.operation i).val), Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.2) (family.operation point.1).property⟩
  agrees := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) (family.agrees point.1)

def read (model : Algebra (signature operations)) : FamilyAlgebra operations where
  carrier := model.carrier
  operation i := (inputName operations model.carrier i).thenDo model.operation
  agrees i := congrArg (guardName operations model.carrier i).val.thenMap model.agrees

theorem read_name (family : FamilyAlgebra operations) : read operations (family.name operations) = family := rfl

theorem name_read (model : Algebra (signature operations)) : (read operations model).name operations = model := by
  have same : ((read operations model).name operations).operation = model.operation :=
    Subtype.ext (Map.equal_of_apply_eq fun ⟨_, _⟩ => rfl)
  cases model
  cases same
  rfl

/-- A strict map of the combined algebras preserves the respective
    original operations, one constructor at a time, and conversely. -/
theorem preserves_iff (source target : Algebra (signature operations)) (move : Move source.carrier target.carrier) :
    Preserves (signature operations) source target move ↔
      ∀ i, ((read operations source).operation i).val.thenMap move.val =
        ((operations i).input.map move).val.thenMap ((read operations target).operation i).val := by
  constructor
  · intro preserved i
    exact congrArg (inputName operations source.carrier i).val.thenMap preserved
  · intro preserved
    exact Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.2) (preserved point.1)

namespace Stage

variable {operations} (stage : Stage (signature operations)) (i : I)

def operationAt : Move ((operations i).input.obj stage.before) stage.after :=
  (inputName operations stage.before i).thenDo stage.operation

theorem original_guard : ((operations i).includeGuard stage.before).val.thenMap (operationAt stage i).val =
    ((operations i).boundary stage.before).val.thenMap stage.inclusion.val :=
  congrArg (guardName operations stage.before i).val.thenMap stage.boundary_eq

/-- Advancing a simultaneous stage retains exactly each operation on its
    original label and earlier arguments, independently of new labels. -/
theorem keeps_operation : ((operations i).input.map stage.inclusion).val.thenMap (operationAt stage.advance i).val =
    (operationAt stage i).val.thenMap stage.advance.inclusion.val :=
  congrArg (inputName operations stage.before i).val.thenMap stage.keeps_previous

end Stage

/-- The ambient weak predicate is closed under the actual coproduct
    maps. In the test model this is coproduct stability of weak
    equivalences between cofibrant carriers. -/
def WeakCoproducts (weak : WeakClass.{u}) : Prop :=
  ∀ {I : Type (u+1)} {source target : I → Context.{u}} (component : ∀ i, Map (source i) (target i)),
    (∀ i, weak (component i)) → weak (tagMap component)

theorem keeps_trivial {weak : WeakClass.{u}} (closed : WeakCoproducts weak)
    (stable : ∀ i, SignatureNativePrefixRecursiveCellAcyclic.Preserves (operations i) weak) :
    SignatureNativePrefixRecursiveCellAcyclic.Preserves (signature operations) weak where
  input change mono tested := closed _ (fun i => (stable i).input change mono tested)
  guard change mono tested := closed _ (fun i => (stable i).guard change mono tested)

section Colimit

variable {J : DirectedStages.{u}} (system : Diagram A J) (family : I → Endofunctor A)

/-- A cube in the actual evaluated tagged arity has a unique label.
    The common-stage condition for its chosen component suffices. -/
theorem keeps_continuity (continuity : ∀ i, (system.cocone.map (family i)).Pointwise) :
    (system.cocone.map (joinedFunctor family)).Pointwise := by
  constructor
  · rintro d ⟨i, point⟩
    obtain ⟨stage, before, reads⟩ := (continuity i).represented point
    exact ⟨stage, ⟨i, before⟩, congrArg (Sigma.mk i) reads⟩
  · rintro a b d ⟨i, first⟩ ⟨j, next⟩ same
    have tag : i = j := congrArg Sigma.fst same
    subst j
    obtain ⟨c, fromA, fromB, reads⟩ := (continuity i).equalized first next (eq_of_heq (Sigma.ext_iff.mp same).2)
    exact ⟨c, fromA, fromB, congrArg (Sigma.mk i) reads⟩

end Colimit

open SignatureNativePrefixRecursiveCellTower.Ordinal in
/-- Retain the entire given family at the final relative completion.
    Both comparisons are obtained from the original labelled components. -/
def completion {O : OrdinalShape.{u}} (base : Stage (signature operations)) (seed : O.Index)
    (noLast : ∀ a, ∃ b, O.before a b)
    (inputs : ∀ i, (((FromStage.history (O := O) _ base seed).before.cocone).map (operations i).input).Pointwise)
    (guards : ∀ i, (((FromStage.history (O := O) _ base seed).before.cocone).map (operations i).guard).Pointwise) :
    (FromStage.history (O := O) (signature operations) base seed).Complete :=
  FromStage.completion (signature operations) base seed noLast
    (keeps_continuity _ (fun i => (operations i).input) inputs)
    (keeps_continuity _ (fun i => (operations i).guard) guards)

end
end NatCubical.Glue.Sections.SignatureNativeIndexedGuardedOperations
