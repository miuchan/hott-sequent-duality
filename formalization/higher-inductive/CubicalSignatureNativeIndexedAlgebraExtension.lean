import CubicalSignatureNativeIndexedGuardedOperations
import CubicalSignatureNativePrefixOrdinalRelativeFree

namespace NatCubical.Glue.Sections.SignatureNativeIndexedAlgebraExtension

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixFiniteCellAttachments (route)
open SignatureNativeIndexedGuardedOperations (signature FamilyAlgebra read inputName guardName preserves_iff)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra Preserves Stage StageMap first)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open PrincipalMatching (OrdinalShape)

universe u

noncomputable section

variable {I J : Type (u+1)} {A : Context.{u}} (older : I → Signature A) (newer : J → Signature A)

def labels : Sum I J → Signature A := Sum.elim older newer

abbrev joint := signature (labels older newer)

def olderPart (model : Algebra (joint older newer)) : FamilyAlgebra older :=
  ⟨model.carrier, fun i => (read (labels older newer) model).operation (.inl i),
    fun i => (read (labels older newer) model).agrees (.inl i)⟩

def newerPart (model : Algebra (joint older newer)) : FamilyAlgebra newer :=
  ⟨model.carrier, fun i => (read (labels older newer) model).operation (.inr i),
    fun i => (read (labels older newer) model).agrees (.inr i)⟩

variable (old : FamilyAlgebra older)

private abbrev newCells := first (signature newer) old.carrier

private def initialValue (label : Sum I J) : Move ((labels older newer label).input.obj old.carrier) (newCells older newer old).after :=
  match label with
  | .inl i => (old.operation i).thenDo (newCells older newer old).inclusion
  | .inr j => (inputName newer old.carrier j).thenDo (newCells older newer old).operation

private theorem initialValue_boundary (label : Sum I J) :
    ((labels older newer label).includeGuard old.carrier).val.thenMap (initialValue older newer old label).val =
      ((labels older newer label).boundary old.carrier).val.thenMap (newCells older newer old).inclusion.val := by
  cases label with
  | inl i => exact congrArg (fun map => map.thenMap (newCells older newer old).inclusion.val) (old.agrees i)
  | inr j => exact congrArg (guardName newer old.carrier j).val.thenMap (newCells older newer old).boundary_eq

/-- Start from the original algebra. At its carrier the old operations
    are already installed, and only the newly named operations attach
    their cells. -/
def base : Stage (joint older newer) where
  before := old.carrier
  after := (newCells older newer old).after
  inclusion := (newCells older newer old).inclusion
  preserves := (newCells older newer old).preserves
  operation := ⟨route (fun label => (initialValue older newer old label).val), Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.2) (initialValue older newer old point.1).property⟩
  boundary_eq := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.2) (initialValue_boundary older newer old point.1)

theorem base_old (i : I) :
    ((inputName (labels older newer) old.carrier (.inl i)).thenDo (base older newer old).operation).val =
      (old.operation i).val.thenMap (base older newer old).inclusion.val := rfl

variable {target : Algebra (joint older newer)} (incoming : Move old.carrier target.carrier)
  (retained : Preserves (signature older) (old.name older) ((olderPart older newer target).name older) incoming)

private abbrev nextMap := StageMap.firstMap ((newerPart older newer target).name newer) incoming

include retained in
private theorem anchor_operations (label : Sum I J) :
    (initialValue older newer old label).val.thenMap (nextMap older newer old incoming).after.val =
      ((labels older newer label).input.map incoming).val.thenMap ((read (labels older newer) target).operation label).val := by
  cases label with
  | inl i =>
    exact (congrArg (old.operation i).val.thenMap (nextMap older newer old incoming).onSeed).trans
      ((preserves_iff older (old.name older) ((olderPart older newer target).name older) incoming).mp retained i)
  | inr j => exact congrArg (inputName newer old.carrier j).val.thenMap (nextMap older newer old incoming).onOperations

/-- A map preserving just the original algebra gives the complete
    relative initial target data. Its values on new cells are forced
    by the target's whole operation. -/
def anchor : StageMap (joint older newer) (base older newer old) target where
  before := incoming
  after := (nextMap older newer old incoming).after
  onSeed := (nextMap older newer old incoming).onSeed
  onOperations := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.2) (anchor_operations older newer old incoming retained point.1)

section Complete

variable {O : OrdinalShape.{u}} {seed : O.Index} (least : ∀ a, O.atOrBefore seed a)
  (complete : (FromStage.history (O := O) (joint older newer) (base older newer old) seed).Complete)

abbrev unit : Move old.carrier complete.algebra.carrier := (FromStage.Relative.baseMap least complete).before

theorem unit_preserves : Preserves (signature older) (old.name older) ((olderPart older newer complete.algebra).name older)
    (unit older newer old least complete) := by
  apply (preserves_iff older (old.name older) ((olderPart older newer complete.algebra).name older)
    (unit older newer old least complete)).mpr
  intro i
  let named := FromStage.Relative.baseMap least complete
  exact (congrArg (old.operation i).val.thenMap named.onSeed).symm.trans
    (congrArg (inputName (labels older newer) old.carrier (.inl i)).val.thenMap named.onOperations)

/-- Free extension of the original algebra by the newly named guarded
    operations, using the original ordinal completion. -/
def extend : Move complete.algebra.carrier target.carrier :=
  FromStage.Relative.extend least complete (anchor older newer old incoming retained)

theorem extend_preserves : Preserves (joint older newer) complete.algebra target
    (extend older newer old incoming retained least complete) :=
  FromStage.Relative.extend_preserves least complete (anchor older newer old incoming retained)

theorem extend_unit : (unit older newer old least complete).val.thenMap
    (extend older newer old incoming retained least complete).val = incoming.val :=
  FromStage.Relative.extend_before least complete (anchor older newer old incoming retained)

variable (candidate : Move complete.algebra.carrier target.carrier)
  (preserved : Preserves (joint older newer) complete.algebra target candidate)
  (agrees : (unit older newer old least complete).val.thenMap candidate.val = incoming.val)

include preserved agrees in
/-- The completed extension is determined by its restriction to the
    original algebra. The added cells have no independent target choices. -/
theorem extend_unique : candidate = extend older newer old incoming retained least complete := by
  let initial := FromStage.Relative.baseMap least complete
  let actual := initial.after.val.thenMap candidate.val
  let next := nextMap older newer old incoming
  have onSeed : (newCells older newer old).inclusion.val.thenMap actual = incoming.val :=
    (congrArg (fun map => map.thenMap candidate.val) initial.onSeed).trans agrees
  have source := congrArg (fun map => map.thenMap candidate.val) initial.onOperations
  have comp := (joint older newer).input.map_comp_val initial.before candidate
  have sameIn : initial.before.thenDo candidate = incoming := Subtype.ext agrees
  have onInput : (base older newer old).operation.val.thenMap actual = (target.evaluate incoming).val :=
    source.trans ((congrArg ((joint older newer).input.map initial.before).val.thenMap preserved).trans
      ((congrArg (fun map => map.thenMap target.operation.val) comp).symm.trans
        (congrArg (fun move => (target.evaluate move).val) sameIn)))
  apply FromStage.Relative.extend_unique least complete (anchor older newer old incoming retained) candidate preserved
  change actual = next.after.val
  apply SignatureNativePrefixCellAttachment.ext _ _
  · exact onSeed.trans next.onSeed.symm
  · apply Map.equal_of_apply_eq
    rintro d ⟨j, value⟩
    exact (congrArg (fun map => map.apply ⟨Sum.inr j, value⟩) onInput).trans
      (congrArg (fun map => map.apply ⟨j, value⟩) next.onOperations).symm

end Complete
end
end NatCubical.Glue.Sections.SignatureNativeIndexedAlgebraExtension
