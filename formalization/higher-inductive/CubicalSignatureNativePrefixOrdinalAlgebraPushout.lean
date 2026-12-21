import CubicalSignatureNativePrefixOrdinalRelativeFree

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.AlgebraPushout

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixRecursiveCellTower.Directed
open SignatureNativePrefixRecursiveCellAcyclic (underAlgebra IsPushout WeakClass)
open SignatureNativePrefixCellAttachment (pushout seed cell glue descend)
open PrincipalMatching (OrdinalShape)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A}
variable (old : Algebra theory) {X Y : Object A} (f : Move X Y) (oldSeed : Move X old.carrier)

private theorem fits :
    oldSeed.val.thenMap old.carrier.project = f.val.thenMap Y.project :=
  oldSeed.property.trans f.property.symm

/-- The original raw pushout of the seed map along the carrier map into
    the old algebra, with its literal slice projection. -/
def raw : Object A :=
  ⟨pushout f.val oldSeed.val,
    SignatureNativePrefixCellAttachment.over f.val oldSeed.val old.carrier.project Y.project (fits old f oldSeed)⟩

def oldLeg : Move old.carrier (raw old f oldSeed) :=
  ⟨seed f.val oldSeed.val, rfl⟩

def newLeg : Move Y (raw old f oldSeed) :=
  ⟨cell f.val oldSeed.val, rfl⟩

theorem raw_square : oldSeed.thenDo (oldLeg old f oldSeed) = f.thenDo (newLeg old f oldSeed) :=
  Subtype.ext (glue f.val oldSeed.val)

variable (monic : Mono f.val)

include monic in
theorem oldLeg_monic : Mono (oldLeg old f oldSeed).val :=
  SignatureNativePrefixCellAttachment.seed_mono f.val oldSeed.val monic

/-- The old algebra's operation enters the new seed by its original
    pushout leg. Only the attaching map out of the common source is monic. -/
def baseStage : Stage theory :=
  underAlgebra old (oldLeg old f oldSeed) (oldLeg_monic old f oldSeed monic)

variable {old f oldSeed}

/-- The two maps into a target algebra with the exact common source
    equation. The old leg preserves the complete operation of the old algebra. -/
structure Cocone (old : Algebra theory) (f : Move X Y) (oldSeed : Move X old.carrier) (target : Algebra theory) where
  fromOld : Move old.carrier target.carrier
  fromY : Move Y target.carrier
  preserves : Preserves theory old target fromOld
  commutes : oldSeed.thenDo fromOld = f.thenDo fromY

namespace Cocone

variable {target : Algebra theory} (data : Cocone old f oldSeed target)

def rawMap : Move (raw old f oldSeed) target.carrier where
  val := descend f.val oldSeed.val data.fromOld.val data.fromY.val (congrArg Subtype.val data.commutes)
  property := SignatureNativePrefixCellAttachment.ext f.val oldSeed.val data.fromOld.property data.fromY.property

theorem rawMap_old : (oldLeg old f oldSeed).thenDo data.rawMap = data.fromOld := rfl

theorem rawMap_new : (newLeg old f oldSeed).thenDo data.rawMap = data.fromY := rfl

def anchor : StageMap theory (baseStage old f oldSeed monic) target where
  before := data.fromOld
  after := data.rawMap
  onSeed := rfl
  onOperations := data.preserves

theorem ext {first next : Cocone old f oldSeed target}
    (fromOld : first.fromOld = next.fromOld) (fromY : first.fromY = next.fromY) : first = next := by
  cases first
  cases next
  cases fromOld
  cases fromY
  rfl

end Cocone

variable {O : OrdinalShape.{u}} {bottom : O.Index} (least : ∀ a, O.atOrBefore bottom a)

abbrev rawHistory := FromStage.history (O := O) theory (baseStage old f oldSeed monic) bottom

variable (complete : (rawHistory (old := old) (f := f) (oldSeed := oldSeed) (O := O) (bottom := bottom) monic).Complete)

def intoCompletion : Move old.carrier complete.algebra.carrier :=
  (Relative.baseMap least complete).before

def seedIntoCompletion : Move Y complete.algebra.carrier :=
  (newLeg old f oldSeed).thenDo (Relative.baseMap least complete).after

theorem intoCompletion_preserves : Preserves theory old complete.algebra (intoCompletion monic least complete) :=
  (congrArg old.operation.val.thenMap (Relative.baseMap least complete).onSeed).symm.trans
    (Relative.baseMap least complete).onOperations

theorem completion_square :
    oldSeed.thenDo (intoCompletion monic least complete) = f.thenDo (seedIntoCompletion monic least complete) := by
  apply Subtype.ext
  exact (congrArg oldSeed.val.thenMap (Relative.baseMap least complete).onSeed).symm.trans
    (congrArg (fun map => map.val.thenMap (Relative.baseMap least complete).after.val) (raw_square old f oldSeed))

theorem intoCompletion_monic : Mono (intoCompletion monic least complete).val :=
  (Relative.baseMap_monic least complete).1

theorem intoCompletion_weak {weak : WeakClass.{u}} (laws : WeakLaws weak)
    (stable : SignatureNativePrefixRecursiveCellAcyclic.Preserves theory weak) (inputWeak : weak f.val) :
    weak (intoCompletion monic least complete).val :=
  (Relative.baseMap_weak least complete laws stable
    (laws.step.pushout (IsPushout.literal f.val oldSeed.val) monic inputWeak)).1

variable {target : Algebra theory} (data : Cocone old f oldSeed target)

/-- Apply the relative ordinal universal property to the literal
    pushout cocone, keeping the already interpreted old operation. -/
def extend : Move complete.algebra.carrier target.carrier :=
  Relative.extend least complete (data.anchor monic)

theorem extend_preserves : Preserves theory complete.algebra target (extend monic least complete data) :=
  Relative.extend_preserves least complete (data.anchor monic)

theorem extend_old : (intoCompletion monic least complete).thenDo (extend monic least complete data) = data.fromOld :=
  Subtype.ext (Relative.extend_before least complete (data.anchor monic))

theorem extend_new : (seedIntoCompletion monic least complete).thenDo (extend monic least complete data) = data.fromY :=
  Subtype.ext (congrArg (newLeg old f oldSeed).val.thenMap (Relative.extend_after least complete (data.anchor monic)))

/-- Agreement on the old algebra and on the new seed determines the
    complete map, because the first relative stage was their actual pushout. -/
theorem extend_unique (candidate : Move complete.algebra.carrier target.carrier)
    (preserved : Preserves theory complete.algebra target candidate)
    (agreesOld : (intoCompletion monic least complete).thenDo candidate = data.fromOld)
    (agreesNew : (seedIntoCompletion monic least complete).thenDo candidate = data.fromY) :
    candidate = extend monic least complete data := by
  apply Relative.extend_unique least complete (data.anchor monic) candidate preserved
  apply SignatureNativePrefixCellAttachment.ext f.val oldSeed.val
  · exact (congrArg (fun map => map.thenMap candidate.val) (Relative.baseMap least complete).onSeed).trans
      (congrArg Subtype.val agreesOld)
  · exact congrArg Subtype.val agreesNew

/-- Read and name the cocone, expressed as strict algebra arrows out of
    the actual completed algebra. -/
abbrev StrictMap (source target : Algebra theory) :=
  { map : Move source.carrier target.carrier // Preserves theory source target map }

def name : StrictMap complete.algebra target :=
  ⟨extend monic least complete data, extend_preserves monic least complete data⟩

def read (map : StrictMap complete.algebra target) : Cocone old f oldSeed target where
  fromOld := (intoCompletion monic least complete).thenDo map.val
  fromY := (seedIntoCompletion monic least complete).thenDo map.val
  preserves := Preserves.thenDo (intoCompletion_preserves monic least complete) map.property
  commutes := Subtype.ext
    (congrArg (fun part => part.val.thenMap map.val.val) (completion_square monic least complete))

theorem read_name : read monic least complete (name monic least complete data) = data :=
  Cocone.ext (extend_old monic least complete data) (extend_new monic least complete data)

theorem name_read (map : StrictMap complete.algebra target) : name monic least complete (read monic least complete map) = map :=
  Subtype.ext (extend_unique monic least complete (read monic least complete map) map.val map.property rfl rfl).symm

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.AlgebraPushout
