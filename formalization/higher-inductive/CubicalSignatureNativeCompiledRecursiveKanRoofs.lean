import CubicalSignatureNativeRecursiveKanTower
import CubicalSignatureNativeIndexedGeneratedTower
import CubicalSignatureCubicalElementRealization
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureNativeCompiledRecursiveKanRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRecursiveCellTower (Move Algebra first)
open SignatureNativeIndexedGuardedOperations (signature)
open SignatureNativeIndexedGeneratedTower (GeneratedRule theories charts compiledChart)
open SignatureNativeIndexedCompiledRules (joined firstChart_cell)
open SignatureNativeIndexedCompiledTower (originalInput originalCell reads_original_boundary)
open SignatureNativeCompiledAttachmentTower (rawSeed rawAttached rawBoundary rawInclusion seedLeg cellLeg)
open SignatureNativePrefixCellAttachment (descend ext)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureNativeRecursiveKanTower (labels theory constructorAlgebra chosenKan free outgoing fromSeed)
open SignatureNativeOrdinalStageInitiality (Under category)
open SignatureCocycleNerveInitiality (InitialAt)
open SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)

universe u x y

noncomputable section

variable {I : Type (u+1)} {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rules : I → Rule entry motion) (X : C.Obj) (specs : ∀ i, GeneratedRule (rules i) X)

private abbrev original := signature (theories rules specs)
private abbrev running := theory (theories rules specs)
private abbrev seedObject := rawSeed (entry := entry) X

abbrev firstStage := first (running rules X specs) (seedObject (entry := entry) X)

private def taggedInput :
    Move ((original rules X specs).input.obj (seedObject (entry := entry) X)) ((running rules X specs).input.obj (seedObject (entry := entry) X)) :=
  ⟨⟨fun point => ⟨.inl point.1, point.2⟩, fun _ _ => rfl⟩, rfl⟩

private def taggedGuard :
    Move ((original rules X specs).guard.obj (seedObject (entry := entry) X)) ((running rules X specs).guard.obj (seedObject (entry := entry) X)) :=
  ⟨⟨fun point => ⟨.inl point.1, point.2⟩, fun _ _ => rfl⟩, rfl⟩

private theorem sameBoundary :
    ((original rules X specs).boundary (seedObject (entry := entry) X)).val.thenMap (firstStage rules X specs).inclusion.val =
      ((original rules X specs).includeGuard (seedObject (entry := entry) X)).val.thenMap
        ((taggedInput rules X specs).val.thenMap (firstStage rules X specs).operation.val) :=
  (congrArg (taggedGuard rules X specs).val.thenMap (firstStage rules X specs).boundary_eq).symm

private def enterStage :
    Move (compiledChart rules specs).stage.after (firstStage rules X specs).after where
  val := descend ((original rules X specs).includeGuard (seedObject (entry := entry) X)).val
    ((original rules X specs).boundary (seedObject (entry := entry) X)).val (firstStage rules X specs).inclusion.val
    ((taggedInput rules X specs).val.thenMap (firstStage rules X specs).operation.val) (sameBoundary rules X specs)
  property := ext ((original rules X specs).includeGuard (seedObject (entry := entry) X)).val ((original rules X specs).boundary (seedObject (entry := entry) X)).val
    (firstStage rules X specs).inclusion.property
    ((congrArg (taggedInput rules X specs).val.thenMap (firstStage rules X specs).operation.property).trans
      (taggedInput rules X specs).property)

variable {Support : Type u} (supported : ∀ i, Supported Support (specs i).arity)

private abbrev support := fun i => (specs i).supportedRule (supported i)

/-- The actual completed model carries all original named recursive
constructors and chosen original Kan operators on a single carrier. -/
abbrev selected : Under (firstStage rules X specs) :=
  free (theories rules specs) (support rules X specs supported) (firstStage rules X specs)

def selectedKan : Kan Cofibrations.original (selected rules X specs supported).algebra.carrier.project :=
  chosenKan (theories rules specs) (selected rules X specs supported).algebra

abbrev seed : Move (seedObject (entry := entry) X) (selected rules X specs supported).algebra.carrier :=
  (selected rules X specs supported).stage.before

/-- Map the actual original compiled labelled pushout into the
completion, over the original result without changing its guards. -/
def attachment : Move (rawAttached (joined rules) X) (selected rules X specs supported).algebra.carrier :=
  ((compiledChart rules specs).enter.thenDo (enterStage rules X specs)).thenDo (selected rules X specs supported).stage.after

theorem attachment_seed : (seedLeg (joined rules) X).thenDo (attachment rules X specs supported) =
    seed rules X specs supported := by
  apply Subtype.ext
  exact (congrArg (fun move => move.val.thenMap ((enterStage rules X specs).val.thenMap
    (selected rules X specs supported).stage.after.val)) (compiledChart rules specs).enter_seed).trans
      (selected rules X specs supported).stage.onSeed

theorem attachment_label (i : I) : (originalCell rules X i).thenDo (attachment rules X specs supported) =
    ((charts rules specs) i).cellMove.thenDo
      ((constructorAlgebra (theories rules specs) (selected rules X specs supported).algebra i).evaluate
        (seed rules X specs supported)) := by
  apply Subtype.ext
  let after := (selected rules X specs supported).stage.after.val
  let first := (firstStage rules X specs).operation.val
  have compiled := congrArg (fun move => (originalInput rules X i).val.thenMap move.val)
    (compiledChart rules specs).enter_cell
  have stageReads := congrArg (fun map => ((charts rules specs) i).cellMove.val.thenMap
    ((SignatureNativeIndexedGuardedOperations.inputName (labels (theories rules specs)) (seedObject (entry := entry) X) (.inl i)).val.thenMap map))
    (selected rules X specs supported).stage.onOperations
  exact (congrArg (fun map => map.thenMap ((enterStage rules X specs).val.thenMap after)) compiled).trans
    ((congrArg (fun map => map.thenMap ((taggedInput rules X specs).val.thenMap (first.thenMap after)))
      (firstChart_cell rules X (theories rules specs) (charts rules specs) i)).trans stageReads)

/-- On the actual written guard the selected recursive constructor
still evaluates the exact original previously checked boundary. -/
theorem attachment_boundary (i : I) :
    (rawInclusion (rules i) X).val.thenMap ((originalCell rules X i).thenDo (attachment rules X specs supported)).val =
      (rawBoundary (rules i) X).val.thenMap (seed rules X specs supported).val :=
  (congrArg (fun map => map.thenMap (attachment rules X specs supported).val) (reads_original_boundary rules X i)).trans
    (congrArg (rawBoundary (rules i) X).val.thenMap (congrArg Subtype.val (attachment_seed rules X specs supported)))

private abbrev eval := SignatureCubicalElements.realize nativeRealization.{u+1}

/-- The ambient marking is the concrete native realization of the
cube-element map on the joint carrier. -/
def marked {U V : Under (firstStage rules X specs)} (move : Under.Hom U V) : Prop :=
  Nonempty (Inverse (eval.map move.val.val))

private theorem identity_marked (object : Under (firstStage rules X specs)) :
    marked rules X specs ((category (firstStage rules X specs)).id object) := by
  unfold marked
  change Nonempty (Inverse (eval.map (SignatureCubicalElements.presheaves.id object.algebra.carrier.total)))
  exact (eval.map_id object.algebra.carrier.total).symm ▸
    ⟨⟨_, PrincipalMatching.SortCategory.id_then _ _, PrincipalMatching.SortCategory.id_then _ _⟩⟩

/-- All original outgoing marked roof nerves under the actual joint
stage contract in every degree toward any strict recursive Kan model. -/
def selectedOutgoing : InitialAt (C := category (firstStage rules X specs))
    (marked rules X specs) (selected rules X specs supported) :=
  outgoing (theories rules specs) (support rules X specs supported) (firstStage rules X specs)
    (marked rules X specs) (identity_marked rules X specs (selected rules X specs supported))

/-- Any joint algebra with a map on the original decoded seed is a
target of the same roof contraction. The first-stage operation values
are evaluated from this map and do not have to be supplied separately. -/
def targetFromSeed (target : Algebra (running rules X specs))
    (names : Move (seedObject (entry := entry) X) target.carrier) : Under (firstStage rules X specs) :=
  fromSeed (theories rules specs) (seedObject (entry := entry) X) target names

end
end NatCubical.Glue.Sections.SignatureNativeCompiledRecursiveKanRoofs
