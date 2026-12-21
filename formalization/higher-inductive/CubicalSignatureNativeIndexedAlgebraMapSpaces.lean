import CubicalSignatureNativeMixedRawFreeOperations
import CubicalSignatureNativeRecursiveAlgebraMapSpaces

namespace NatCubical.Glue.Sections.SignatureNativeIndexedAlgebraMapSpaces

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature Algebra)
open SignatureNativeIndexedGuardedOperations (joinedFunctor joinedObject signature read inputName)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction composeCube constantCube StrictMaps CarrierMaps OperationMaps
  sourceOperation targetOperation CoherentMaps coherent_end pairedOperations)
open SignatureNativePrefixRelativeMapSpaces (Space restrict)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths endpoint)

universe u

noncomputable section

variable {I : Type (u+1)} {A : Context.{u}} {X Y : I → Object A}

private def taggedCube {d : Nat} (components : ∀ i, (Space (X i).project (Y i).project).At d) :
    (Space (joinedObject X).project (joinedObject Y).project).At d where
  val := ⟨fun point => ⟨point.1.1, (components point.1.1).val.apply (point.1.2, point.2)⟩,
    fun point sub => congrArg (Sigma.mk point.1.1) ((components point.1.1).val.natural (point.1.2, point.2) sub)⟩
  property := Map.equal_of_apply_eq fun point => congrArg (fun f => f.apply (point.1.2, point.2))
    (components point.1.1).property

/-- The family action retains each constructor name and uses the exact
    parameterized arity action for that original component. -/
def joinedAction (arities : I → Endofunctor A) (actions : ∀ i, ArityAction (arities i)) :
    ArityAction (joinedFunctor arities) where
  apply {X Y} := ⟨fun point => taggedCube (fun i => (actions i).apply.apply point), fun point sub => by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e site
    exact congrArg (Sigma.mk (β := fun i => ((arities i).obj Y).total.At e) site.1.1)
      (congrArg (fun cube => cube.val.apply (site.1.2, site.2)) ((actions site.1.1).apply.natural point sub))⟩
  constant {X Y} d change := Subtype.ext (Map.equal_of_apply_eq fun {e} site =>
    congrArg (Sigma.mk (β := fun i => ((arities i).obj Y).total.At e) site.1.1)
      (congrArg (fun cube => cube.val.apply (site.1.2, site.2)) ((actions site.1.1).constant d change)))
  compose {X Y Z d} first next := Subtype.ext (Map.equal_of_apply_eq fun {e} site =>
    congrArg (Sigma.mk (β := fun i => ((arities i).obj Z).total.At e) site.1.1)
      (congrArg (fun cube => cube.val.apply (site.1.2, site.2)) ((actions site.1.1).compose first next)))

variable (operations : I → Signature A) (actions : ∀ i, ArityAction (operations i).input)

abbrev action := joinedAction (fun i => (operations i).input) actions

def component (model : Algebra (signature operations)) (i : I) : Algebra (operations i) :=
  ⟨model.carrier, (read operations model).operation i, (read operations model).agrees i⟩

variable (source target : Algebra (signature operations))

private abbrev C (i : I) := component operations source i
private abbrev D (i : I) := component operations target i

def readOperation (i : I) : Map (OperationMaps source target) (OperationMaps (C operations source i) (D operations target i)) :=
  restrict ((operations i).input.obj source.carrier).project target.carrier.project
    ((signature operations).input.obj source.carrier).project (inputName operations source.carrier i).val
    (inputName operations source.carrier i).property

private def nameOperation {d : Nat} (pieces : ∀ i, (OperationMaps (C operations source i) (D operations target i)).At d) :
    (OperationMaps source target).At d where
  val := ⟨fun point => (pieces point.1.1).val.apply (point.1.2, point.2),
    fun point sub => (pieces point.1.1).val.natural (point.1.2, point.2) sub⟩
  property := Map.equal_of_apply_eq fun point => congrArg (fun f => f.apply (point.1.2, point.2)) (pieces point.1.1).property

private theorem read_nameOperation {d : Nat} (pieces : ∀ i, (OperationMaps (C operations source i) (D operations target i)).At d)
    (i : I) : (readOperation operations source target i).apply (nameOperation operations source target pieces) = pieces i := rfl

private theorem name_readOperation {d : Nat} (cube : (OperationMaps source target).At d) :
    nameOperation operations source target (fun i => (readOperation operations source target i).apply cube) = cube :=
  Subtype.ext (Map.equal_of_apply_eq fun ⟨⟨_, _⟩, _⟩ => rfl)

private theorem operation_ext {d : Nat} {first next : (OperationMaps source target).At d}
    (all : ∀ i, (readOperation operations source target i).apply first = (readOperation operations source target i).apply next) :
    first = next :=
  (name_readOperation operations source target first).symm.trans
    ((congrArg (nameOperation operations source target) (funext all)).trans (name_readOperation operations source target next))

private theorem source_reads {d : Nat} (cube : (CarrierMaps source target).At d) (i : I) :
    (readOperation operations source target i).apply ((sourceOperation source target).apply cube) =
      (sourceOperation (C operations source i) (D operations target i)).apply cube := rfl

private theorem target_reads {d : Nat} (cube : (CarrierMaps source target).At d) (i : I) :
    (readOperation operations source target i).apply ((targetOperation (action operations actions) source target).apply cube) =
      (targetOperation (actions i) (C operations source i) (D operations target i)).apply cube :=
  Subtype.ext (Map.equal_of_apply_eq fun _ => rfl)

/-- Strictness of a parameterized carrier map is the original condition
    at every label, with the same shared carrier map and clock. -/
theorem strict_iff {d : Nat} (cube : (CarrierMaps source target).At d) :
    (sourceOperation source target).apply cube = (targetOperation (action operations actions) source target).apply cube ↔
      ∀ i, (sourceOperation (C operations source i) (D operations target i)).apply cube =
        (targetOperation (actions i) (C operations source i) (D operations target i)).apply cube := by
  constructor
  · intro same i
    exact (source_reads operations source target cube i).symm.trans
      ((congrArg (readOperation operations source target i).apply same).trans (target_reads operations actions source target cube i))
  · intro same
    exact operation_ext operations source target fun i => (source_reads operations source target cube i).trans
      ((same i).trans (target_reads operations actions source target cube i).symm)

section Paths

private abbrev componentOperations (i : I) := OperationMaps (C operations source i) (D operations target i)

/-- A single carrier cube and one whole operation path at each actual
    constructor. The paths share the same exterior parameter. -/
structure IndexedWitness (d : Nat) where
  carrier : (CarrierMaps source target).At d
  witness : ∀ i, (paths (componentOperations operations source target i)).At d
  ends : ∀ i side, (componentOperations operations source target i).restrict (witness i) (CubeSub.close side) =
    (pairedOperations (actions i) (C operations source i) (D operations target i)).apply carrier side

namespace IndexedWitness

variable {operations actions source target} {d : Nat} (data : IndexedWitness operations actions source target d)

theorem ext {first next : IndexedWitness operations actions source target d}
    (carrier : first.carrier = next.carrier) (witness : first.witness = next.witness) : first = next := by
  cases first
  cases next
  cases carrier
  cases witness
  rfl

def pull {e : Nat} (sub : CubeSub d e) : IndexedWitness operations actions source target e where
  carrier := (CarrierMaps source target).restrict data.carrier sub
  witness i := (paths (componentOperations operations source target i)).restrict (data.witness i) sub
  ends i side := by
    let ambient := componentOperations operations source target i
    have moved := Box.end_restrict (context := ambient) (data.witness i) sub side
    exact moved.symm.trans
      ((congrArg (fun cube => ambient.restrict cube sub) (data.ends i side)).trans
        (congrFun ((pairedOperations (actions i) (C operations source i) (D operations target i)).natural data.carrier sub) side))

end IndexedWitness

def IndexedWitnesses : Context.{u} where
  At := IndexedWitness operations actions source target
  restrict data sub := data.pull sub
  identity data := IndexedWitness.ext ((CarrierMaps source target).identity data.carrier)
    (funext fun i => (paths (componentOperations operations source target i)).identity (data.witness i))
  compose data first next := IndexedWitness.ext ((CarrierMaps source target).compose data.carrier first next)
    (funext fun i => (paths (componentOperations operations source target i)).compose (data.witness i) first next)
  congruent {_ _} data {_ _} same := IndexedWitness.ext ((CarrierMaps source target).congruent data.carrier same)
    (funext fun i => (paths (componentOperations operations source target i)).congruent (data.witness i) same)

private theorem paired_reads {d : Nat} (cube : (CarrierMaps source target).At d) (i : I) (side : Bool) :
    (readOperation operations source target i).apply ((pairedOperations (action operations actions) source target).apply cube side) =
      (pairedOperations (actions i) (C operations source i) (D operations target i)).apply cube side := by
  cases side
  · exact source_reads operations source target cube i
  · exact target_reads operations actions source target cube i

private def splitWitness {d : Nat} (full : (CoherentMaps (action operations actions) source target).At d) :
    IndexedWitness operations actions source target d where
  carrier := full.val.1
  witness i := (readOperation operations source target i).apply full.val.2
  ends i side := by
    have ended : (OperationMaps source target).restrict full.val.2 (CubeSub.close side) =
        (pairedOperations (action operations actions) source target).apply full.val.1 side :=
      congrFun full.property side
    exact ((readOperation operations source target i).natural full.val.2 (CubeSub.close side)).trans
      ((congrArg (readOperation operations source target i).apply ended).trans
        (paired_reads operations actions source target full.val.1 i side))

private def joinWitness {d : Nat} (data : IndexedWitness operations actions source target d) :
    (CoherentMaps (action operations actions) source target).At d :=
  ⟨(data.carrier, nameOperation operations source target data.witness), funext fun side => by
    let whole := nameOperation operations source target data.witness
    apply operation_ext operations source target
    intro i
    exact ((readOperation operations source target i).natural whole (CubeSub.close side)).symm.trans
      ((congrArg (fun cube => (componentOperations operations source target i).restrict cube (CubeSub.close side))
        (read_nameOperation operations source target data.witness i)).trans
        ((data.ends i side).trans (paired_reads operations actions source target data.carrier i side).symm))⟩

/-- Whole coherence for a simultaneous family is equivalent to the
    original whole coherences component by component over one carrier map. -/
def coherentIso : Iso (CoherentMaps (action operations actions) source target) (IndexedWitnesses operations actions source target) where
  forward := ⟨splitWitness operations actions source target, fun point sub => IndexedWitness.ext rfl
    (funext fun i => (readOperation operations source target i).natural point.val.2 sub.lift)⟩
  backward := ⟨joinWitness operations actions source target, fun point sub => by
    apply Subtype.ext
    refine Prod.ext rfl (operation_ext operations source target ?_)
    intro i
    let whole := nameOperation operations source target point.witness
    exact ((readOperation operations source target i).natural whole sub.lift).trans
      ((congrArg (fun cube => (componentOperations operations source target i).restrict cube sub.lift)
        (read_nameOperation operations source target point.witness i)).trans
        (read_nameOperation operations source target (point.pull sub).witness i).symm)⟩
  backward_forward point := Subtype.ext (Prod.ext rfl (name_readOperation operations source target point.val.2))
  forward_backward point := IndexedWitness.ext rfl (funext fun i => read_nameOperation operations source target point.witness i)

end Paths
end
end NatCubical.Glue.Sections.SignatureNativeIndexedAlgebraMapSpaces
