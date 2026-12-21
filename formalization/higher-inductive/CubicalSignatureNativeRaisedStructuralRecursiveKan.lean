import CubicalSignatureNativeRaisedStructuralRule
import CubicalSignatureCubicalElementRealization
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureNativeRaisedStructuralRecursiveKan

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject)
open SignatureNativeRaisedStructuralRule
  (Rule originalStage raisedStage nameStage nameInput stage_seed stage_cell stage_result)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra first)
open SignatureNativeIndexedSupportedCompletion (SupportedRule)
open SignatureNativeIndexedGuardedOperations (inputName guardName)
open SignatureNativeRecursiveKanTower (labels theory free chosenKan constructorAlgebra outgoing fromSeed)
open SignatureNativePrefixCellAttachment (descend ext)
open SignatureNativeOrdinalStageInitiality (Under category)
open SignatureCocycleNerveInitiality (InitialAt)
open SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

universe u

noncomputable section

variable {I : Type (u+1)} {A : Context.{u}} (rules : I → Rule A)

abbrev Label (I : Type (u+1)) := ULift.{u+2,u+1} I

abbrev operations (i : Label I) : Signature (raised A) := (rules i.down).raisedRule

/-- One common support for every original constructor label and its
actual structural arity and guard. -/
abbrev familySupport := Σ i : I, (rules i).promote.support

def supported (i : Label I) : SupportedRule (familySupport rules) (operations rules i) :=
  (rules i.down).supported.embed
    ⟨fun code => (⟨i.down, code⟩ : familySupport rules), fun _ _ same => eq_of_heq (Sigma.mk.inj same).2⟩

variable (seed : Object A)

abbrev firstStage := first (theory (operations rules)) (raiseObject seed)

/-- All original promoted operators and the actual chosen Kan
operators act on the same recursively growing carrier. -/
abbrev selected : Under (firstStage rules seed) :=
  free (operations rules) (supported rules) (firstStage rules seed)

def selectedKan : Kan Cofibrations.original (selected rules seed).algebra.carrier.project :=
  chosenKan (operations rules) (selected rules seed).algebra

def targetFromSeed (target : Algebra (theory (operations rules)))
    (named : Move (raiseObject seed) target.carrier) : Under (firstStage rules seed) :=
  fromSeed (operations rules) (raiseObject seed) target named

private abbrev inputAt (i : I) := inputName (labels (operations rules)) (raiseObject seed) (.inl ⟨i⟩)
private abbrev guardAt (i : I) := guardName (labels (operations rules)) (raiseObject seed) (.inl ⟨i⟩)

private theorem agrees (i : I) :
    ((rules i).raisedRule.boundary (raiseObject seed)).val.thenMap (firstStage rules seed).inclusion.val =
      ((rules i).raisedRule.includeGuard (raiseObject seed)).val.thenMap
        ((inputAt rules seed i).val.thenMap (firstStage rules seed).operation.val) :=
  (congrArg (guardAt rules seed i).val.thenMap (firstStage rules seed).boundary_eq).symm

private def intoJoint (i : I) : Move (raisedStage (rules i) seed).after (firstStage rules seed).after where
  val := descend ((rules i).raisedRule.includeGuard (raiseObject seed)).val
    ((rules i).raisedRule.boundary (raiseObject seed)).val (firstStage rules seed).inclusion.val
    ((inputAt rules seed i).val.thenMap (firstStage rules seed).operation.val) (agrees rules seed i)
  property := ext ((rules i).raisedRule.includeGuard (raiseObject seed)).val
    ((rules i).raisedRule.boundary (raiseObject seed)).val (firstStage rules seed).inclusion.property
    ((congrArg (inputAt rules seed i).val.thenMap (firstStage rules seed).operation.property).trans
      (inputAt rules seed i).property)

def originalSeed : Map seed.total (selected rules seed).algebra.carrier.total :=
  (⟨ULift.up, fun _ _ => rfl⟩ : Map seed.total (raised seed.total)).thenMap (selected rules seed).stage.before.val

/-- Each original labelled first attachment is interpreted with its
own actual guard, seed, input and result index. -/
def originalAttachment (i : I) : Map (originalStage (rules i) seed).after.total (selected rules seed).algebra.carrier.total :=
  (nameStage (rules i) seed).thenMap ((intoJoint rules seed i).thenDo (selected rules seed).stage.after).val

theorem attachment_seed (i : I) :
    (originalStage (rules i) seed).inclusion.val.thenMap (originalAttachment rules seed i) = originalSeed rules seed :=
  (congrArg (fun map => map.thenMap ((intoJoint rules seed i).thenDo (selected rules seed).stage.after).val)
    (stage_seed (rules i) seed)).trans
    (congrArg (⟨ULift.up, fun _ _ => rfl⟩ : Map seed.total (raised seed.total)).thenMap (selected rules seed).stage.onSeed)

theorem attachment_cell (i : I) :
    (originalStage (rules i) seed).operation.val.thenMap (originalAttachment rules seed i) =
      (nameInput (rules i) seed).thenMap
        ((constructorAlgebra (operations rules) (selected rules seed).algebra ⟨i⟩).evaluate
          (selected rules seed).stage.before).val :=
  (congrArg (fun map => map.thenMap ((intoJoint rules seed i).thenDo (selected rules seed).stage.after).val)
    (stage_cell (rules i) seed)).trans
    (congrArg ((nameInput (rules i) seed).thenMap (inputAt rules seed i).val).thenMap
      (selected rules seed).stage.onOperations)

theorem attachment_boundary (i : I) :
    ((rules i).original.includeGuard seed).val.thenMap
        ((originalStage (rules i) seed).operation.val.thenMap (originalAttachment rules seed i)) =
      ((rules i).original.boundary seed).val.thenMap (originalSeed rules seed) :=
  (congrArg (fun map => map.thenMap (originalAttachment rules seed i)) (originalStage (rules i) seed).boundary_eq).trans
    (congrArg ((rules i).original.boundary seed).val.thenMap (attachment_seed rules seed i))

theorem attachment_result (i : I) :
    (originalAttachment rules seed i).thenMap (selected rules seed).algebra.carrier.project =
      (originalStage (rules i) seed).after.project.thenMap (⟨ULift.up, fun _ _ => rfl⟩ : Map A (raised A)) :=
  (congrArg (nameStage (rules i) seed).thenMap ((intoJoint rules seed i).thenDo
    (selected rules seed).stage.after).property).trans (stage_result (rules i) seed)

private abbrev eval := SignatureCubicalElements.realize nativeRealization.{u+2}

def marked {X Y : Under (firstStage rules seed)} (move : Under.Hom X Y) : Prop :=
  Nonempty (Inverse (eval.map move.val.val))

private theorem identity_marked (X : Under (firstStage rules seed)) :
    marked rules seed ((category (firstStage rules seed)).id X) := by
  change Nonempty (Inverse (eval.map (SignatureCubicalElements.presheaves.id X.algebra.carrier.total)))
  exact (eval.map_id X.algebra.carrier.total).symm ▸
    ⟨⟨_, PrincipalMatching.SortCategory.id_then _ _, PrincipalMatching.SortCategory.id_then _ _⟩⟩

/-- The outgoing original marked roofs contract in every degree for
the selected joint model under its original seed. -/
def selectedOutgoing : InitialAt (C := category (firstStage rules seed))
    (marked rules seed) (selected rules seed) :=
  outgoing (operations rules) (supported rules) (firstStage rules seed)
    (marked rules seed) (identity_marked rules seed (selected rules seed))

end
end NatCubical.Glue.Sections.SignatureNativeRaisedStructuralRecursiveKan
