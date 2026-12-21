import CubicalSignatureNativeRaisedTableReadback
import CubicalSignatureNativeCompiledTableTower
import CubicalSignatureCubicalElementRealization
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureNativeRaisedRecursiveKanRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (WrittenTable Support raiseObject)
open SignatureNativeRaisedTableReadback (oldStage newStage nameStage stage_seed stage_result stage_cell nameInput)
open SignatureNativePrefixRecursiveCellTower (Object Move first)
open SignatureNativeIndexedSupportedCompletion (SupportedRule)
open SignatureNativeIndexedGuardedOperations (inputName guardName)
open SignatureNativeRecursiveKanTower (labels theory free chosenKan constructorAlgebra outgoing)
open SignatureNativePrefixCellAttachment (descend ext)
open SignatureNativeOrdinalStageInitiality (Under category)
open SignatureCocycleNerveInitiality (InitialAt)
open SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

universe u

noncomputable section

variable {I : Type (u+1)} (written : I → WrittenTable.{u}) {A : Context.{u}} (seed : Object A)

private abbrev Label (I : Type (u+1)) := ULift.{u+2,u+1} I

abbrev operations (A : Context.{u}) : Label I → SignatureNativePrefixRecursiveCellTower.Signature (raised A) :=
  fun i => (written i.down).promoted A

/-- Arbitrarily many original table rules in this universe share one
support after raising. The code retains the original constructor label. -/
abbrev familySupport := Σ i : I, Support (written i).projection

def supported (A : Context.{u}) (i : Label I) :
    SupportedRule (familySupport written) (operations written A i) :=
  ((written i.down).supported A).embed
    ⟨fun code => (⟨i.down, code⟩ : familySupport written), fun _ _ same => eq_of_heq (Sigma.mk.inj same).2⟩

abbrev firstStage := first (theory (operations written A)) (raiseObject seed)

/-- The free recursive Kan carrier is built from the old seed, the
original promoted guarded tables, and the native cap-and-wall labels.
The original tables can use the new recursive and Kan cells. -/
abbrev selected : Under (firstStage written seed) :=
  free (operations written A) (supported written A) (firstStage written seed)

def selectedKan : Kan Cofibrations.original (selected written seed).algebra.carrier.project :=
  chosenKan (operations written A) (selected written seed).algebra

private abbrev inputAt (i : I) := inputName (labels (operations written A)) (raiseObject seed) (.inl ⟨i⟩)

private abbrev guardAt (i : I) := guardName (labels (operations written A)) (raiseObject seed) (.inl ⟨i⟩)

private theorem agrees (i : I) :
    (((written i).promoted A).boundary (raiseObject seed)).val.thenMap (firstStage written seed).inclusion.val =
      (((written i).promoted A).includeGuard (raiseObject seed)).val.thenMap
        ((inputAt written seed i).val.thenMap (firstStage written seed).operation.val) :=
  (congrArg (guardAt written seed i).val.thenMap (firstStage written seed).boundary_eq).symm

private def intoJoint (i : I) : Move (newStage seed (written i)).after (firstStage written seed).after where
  val := descend (((written i).promoted A).includeGuard (raiseObject seed)).val
    (((written i).promoted A).boundary (raiseObject seed)).val (firstStage written seed).inclusion.val
    ((inputAt written seed i).val.thenMap (firstStage written seed).operation.val) (agrees written seed i)
  property := ext (((written i).promoted A).includeGuard (raiseObject seed)).val
    (((written i).promoted A).boundary (raiseObject seed)).val (firstStage written seed).inclusion.property
    ((congrArg (inputAt written seed i).val.thenMap (firstStage written seed).operation.property).trans
      (inputAt written seed i).property)

/-- The selected result admits the actual original first pushout, over
the same result index and the same typed written boundary. -/
def originalAttachment (i : I) : Map (oldStage seed (written i)).after.total (selected written seed).algebra.carrier.total :=
  (nameStage seed (written i)).thenMap ((intoJoint written seed i).thenDo (selected written seed).stage.after).val

def originalSeed : Map seed.total (selected written seed).algebra.carrier.total :=
  (⟨ULift.up, fun _ _ => rfl⟩ : Map seed.total (raised seed.total)).thenMap (selected written seed).stage.before.val

theorem attachment_seed (i : I) :
    (oldStage seed (written i)).inclusion.val.thenMap (originalAttachment written seed i) = originalSeed written seed :=
  (congrArg (fun map => map.thenMap ((intoJoint written seed i).thenDo (selected written seed).stage.after).val)
    (stage_seed seed (written i))).trans
    (congrArg (⟨ULift.up, fun _ _ => rfl⟩ : Map seed.total (raised seed.total)).thenMap (selected written seed).stage.onSeed)

theorem attachment_cell (i : I) :
    (oldStage seed (written i)).operation.val.thenMap (originalAttachment written seed i) =
      (nameInput (written i).projection seed).thenMap
        ((constructorAlgebra (operations written A) (selected written seed).algebra ⟨i⟩).evaluate
          (selected written seed).stage.before).val :=
  (congrArg (fun map => map.thenMap ((intoJoint written seed i).thenDo (selected written seed).stage.after).val)
    (stage_cell seed (written i))).trans
    (congrArg ((nameInput (written i).projection seed).thenMap (inputAt written seed i).val).thenMap
      (selected written seed).stage.onOperations)

theorem attachment_boundary (i : I) :
    (((written i).original A).includeGuard seed).val.thenMap
        ((oldStage seed (written i)).operation.val.thenMap (originalAttachment written seed i)) =
      (((written i).original A).boundary seed).val.thenMap (originalSeed written seed) :=
  (congrArg (fun map => map.thenMap (originalAttachment written seed i)) (oldStage seed (written i)).boundary_eq).trans
    (congrArg (((written i).original A).boundary seed).val.thenMap (attachment_seed written seed i))

theorem attachment_result (i : I) :
    (originalAttachment written seed i).thenMap (selected written seed).algebra.carrier.project =
      (oldStage seed (written i)).after.project.thenMap (⟨ULift.up, fun _ _ => rfl⟩ : Map A (raised A)) :=
  (congrArg (nameStage seed (written i)).thenMap ((intoJoint written seed i).thenDo
    (selected written seed).stage.after).property).trans (stage_result seed (written i))

private abbrev eval := SignatureCubicalElements.realize nativeRealization.{u+2}

/-- Mark strict recursive Kan maps by their actual realized cubical
element maps in the promoted universe. -/
def marked {X Y : Under (firstStage written seed)} (move : Under.Hom X Y) : Prop :=
  Nonempty (Inverse (eval.map move.val.val))

private theorem identity_marked (X : Under (firstStage written seed)) :
    marked written seed ((category (firstStage written seed)).id X) := by
  change Nonempty (Inverse (eval.map (SignatureCubicalElements.presheaves.id X.algebra.carrier.total)))
  exact (eval.map_id X.algebra.carrier.total).symm ▸
    ⟨⟨_, PrincipalMatching.SortCategory.id_then _ _, PrincipalMatching.SortCategory.id_then _ _⟩⟩

/-- The original-seeded result has contractible outgoing strict marked
roof nerves in all degrees among the promoted recursive Kan models. -/
def selectedOutgoing : InitialAt (C := category (firstStage written seed))
    (marked written seed) (selected written seed) :=
  outgoing (operations written A) (supported written A) (firstStage written seed)
    (marked written seed) (identity_marked written seed (selected written seed))

section Native

open SignatureNativeCompiledTableTower (Index entry rule firstChart)
open SignatureNativeCompiledAttachmentTower (rawSeed rawAttached rawBoundary rawInclusion seedLeg cellLeg)

variable (model : SignatureNativeDependentSorts.Model Index.{u})

private abbrev nativeSeed := rawSeed (entry := entry) model

abbrev compiledRule (i : I) :=
  rule (written i).projection (written i).face (written i).select (written i).selects

private abbrev compiledChart (i : I) :=
  firstChart (written i).projection (written i).face (written i).select (written i).selects model

/-- At the actual terminal-result native model, use the original
compiler's exact chart for its written table. This carries its original
compiled attachment into the promoted recursive Kan carrier. -/
def compiledAttachment (i : I) : Map (rawAttached (compiledRule written i) model).total
    (selected written (nativeSeed model)).algebra.carrier.total :=
  (compiledChart written model i).enter.val.thenMap (originalAttachment written (nativeSeed model) i)

theorem compiled_seed (i : I) :
    (seedLeg (compiledRule written i) model).val.thenMap (compiledAttachment written model i) =
      originalSeed written (nativeSeed model) :=
  (congrArg (fun read => read.val.thenMap (originalAttachment written (nativeSeed model) i))
    (compiledChart written model i).enter_seed).trans (attachment_seed written (nativeSeed model) i)

theorem compiled_cell (i : I) :
    (cellLeg (compiledRule written i) model).val.thenMap (compiledAttachment written model i) =
      ((compiledChart written model i).cellMove.val.thenMap (nameInput (written i).projection (nativeSeed model))).thenMap
        ((constructorAlgebra (operations written Index.{u}) (selected written (nativeSeed model)).algebra ⟨i⟩).evaluate
          (selected written (nativeSeed model)).stage.before).val :=
  (congrArg (fun read => read.val.thenMap (originalAttachment written (nativeSeed model) i))
    (compiledChart written model i).enter_cell).trans
    (congrArg (compiledChart written model i).cellMove.val.thenMap (attachment_cell written (nativeSeed model) i))

theorem compiled_boundary (i : I) :
    (rawInclusion (compiledRule written i) model).val.thenMap
        ((cellLeg (compiledRule written i) model).val.thenMap (compiledAttachment written model i)) =
      (rawBoundary (compiledRule written i) model).val.thenMap (originalSeed written (nativeSeed model)) :=
  (congrArg (fun map => map.thenMap (compiledAttachment written model i))
    (SignatureNativePrefixCellAttachment.glue (rawInclusion (compiledRule written i) model).val
      (rawBoundary (compiledRule written i) model).val)).symm.trans
    (congrArg (rawBoundary (compiledRule written i) model).val.thenMap (compiled_seed written model i))

theorem compiled_result (i : I) :
    (compiledAttachment written model i).thenMap (selected written (nativeSeed model)).algebra.carrier.project =
      (rawAttached (compiledRule written i) model).project.thenMap
        (⟨ULift.up, fun _ _ => rfl⟩ : Map Index.{u} (raised Index.{u})) :=
  (congrArg (compiledChart written model i).enter.val.thenMap (attachment_result written (nativeSeed model) i)).trans
    (congrArg (fun map => map.thenMap (⟨ULift.up, fun _ _ => rfl⟩ : Map Index.{u} (raised Index.{u})))
      (compiledChart written model i).enter.property)

end Native

end
end NatCubical.Glue.Sections.SignatureNativeRaisedRecursiveKanRoofs
