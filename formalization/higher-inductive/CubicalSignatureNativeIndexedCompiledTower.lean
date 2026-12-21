import CubicalSignatureNativeIndexedCompiledRules
import CubicalSignatureNativeIndexedGuardedMapSpaces

namespace NatCubical.Glue.Sections.SignatureNativeIndexedCompiledTower

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature Algebra)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawCell rawAttached rawInclusion rawBoundary seedLeg cellLeg)
open SignatureNativeIndexedCompiledRules (joined inputLabel guardLabel firstChart firstChart_cell)
open SignatureNativeIndexedGuardedMapSpaces (joinedGuardedAction)
open SignatureNativeIndexedAlgebraMapSpaces (component)
open SignatureNativeIndexedGuardedOperations (signature inputName)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction pre)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open PrincipalMatching (SortCategory DirectedStages OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y

noncomputable section

variable {I : Type (u+1)} {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rules : I → Rule entry motion) (X : C.Obj) (theories : I → Signature (D.space X))
  (charts : ∀ i, FirstStageChart (rules i) X (theories i))
  (actions : ∀ i, GuardedAction (theories i))

abbrev chart := firstChart rules X theories charts
abbrev action := joinedGuardedAction theories actions

def originalInput (i : I) : Move (rawCell (rules i) X) (rawCell (joined rules) X) :=
  ⟨(inputLabel rules i).map X, rfl⟩

/-- The labelled compiled cell includes into the one actual joint
    attachment, in the original declared result slice. -/
def originalCell (i : I) : Move (rawCell (rules i) X) (rawAttached (joined rules) X) :=
  (originalInput rules X i).thenDo (cellLeg (joined rules) X)

theorem reads_original_boundary (i : I) :
    (rawInclusion (rules i) X).val.thenMap (originalCell rules X i).val =
      (rawBoundary (rules i) X).val.thenMap (seedLeg (joined rules) X).val :=
  (congrArg ((guardLabel rules i).map X).thenMap
    (SignatureNativePrefixCellAttachment.glue ((rawInclusion (joined rules) X).val) ((rawBoundary (joined rules) X).val))).symm

theorem evaluation_at_label (target : Algebra (signature theories)) {d : Nat}
    (seed : (FirstStageChart.SeedMaps (entry := entry) (X := X) target).At d) (i : I) :
    (pre (originalInput rules X i)).apply
        (((chart rules X theories charts).cellEvaluation (action X theories actions) target).apply seed) =
      (((charts i).cellEvaluation (actions i) (component theories target i)).apply seed) :=
  Subtype.ext (Map.equal_of_apply_eq fun _ => rfl)

/-- The equation on the actual joint cell is precisely the family of
    original component equations on its label inclusions. -/
theorem cell_condition_iff (target : Algebra (signature theories)) {d : Nat}
    (seed : (FirstStageChart.SeedMaps (entry := entry) (X := X) target).At d)
    (after : (FirstStageChart.AttachmentMaps (rule := joined rules) (X := X) target).At d) :
    (pre (cellLeg (joined rules) X)).apply after =
        ((chart rules X theories charts).cellEvaluation (action X theories actions) target).apply seed ↔
      ∀ i, (pre (originalCell rules X i)).apply after =
        ((charts i).cellEvaluation (actions i) (component theories target i)).apply seed := by
  constructor
  · intro all i
    exact (congrArg (pre (originalInput rules X i)).apply all).trans
      (evaluation_at_label rules X theories charts actions target seed i)
  · intro components
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    rintro e ⟨⟨i, point⟩, parameter⟩
    have equality := (components i).trans (evaluation_at_label rules X theories charts actions target seed i).symm
    exact congrArg (fun cube => cube.val.apply (point, parameter)) equality

section Ordinal

variable {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ i, ∃ j, O.before i j)

abbrev history := FromStage.history (O := O) (signature theories) (chart rules X theories charts).stage start

/-- Componentwise directed continuity suffices on the single actual
    mixed history, including limit stages at which other labels add inputs. -/
def complete
    (inputContinuous : ∀ i {J : DirectedStages.{u}} (system : Diagram (D.space X) J),
      (system.cocone.map (theories i).input).Pointwise)
    (guardContinuous : ∀ i {J : DirectedStages.{u}} (system : Diagram (D.space X) J),
      (system.cocone.map (theories i).guard).Pointwise) : (history rules X theories charts start).Complete :=
  SignatureNativeIndexedGuardedOperations.completion theories (chart rules X theories charts).stage start noLast
    (fun i => inputContinuous i (history rules X theories charts start).before)
    (fun i => guardContinuous i (history rules X theories charts start).before)

variable {start} (least : ∀ stage, O.atOrBefore start stage)
  (finished : (history rules X theories charts start).Complete)

def mappingIso (target : Algebra (signature theories)) :
    Iso (StrictMaps (action X theories actions).input finished.algebra target)
      ((chart rules X theories charts).AttachmentCubes (action X theories actions) target) :=
  (chart rules X theories charts).completionIso (action X theories actions) target least finished

theorem unit_seed :
    (seedLeg (joined rules) X).thenDo ((chart rules X theories charts).attachmentUnit least finished) =
      (chart rules X theories charts).seedUnit least finished :=
  (chart rules X theories charts).attachmentUnit_seed least finished

/-- Each original compiled label is read through its own comparison and
    the original operation at the common seed of the completed tower. -/
theorem unit_at_label (i : I) :
    (originalCell rules X i).thenDo ((chart rules X theories charts).attachmentUnit least finished) =
      (charts i).cellMove.thenDo
        ((component theories finished.algebra i).evaluate ((chart rules X theories charts).seedUnit least finished)) := by
  apply Subtype.ext
  have unit := congrArg (fun move => (originalInput rules X i).val.thenMap move.val)
    ((chart rules X theories charts).attachmentUnit_cell least finished)
  exact unit.trans (congrArg (fun map => map.thenMap (finished.algebra.evaluate
    ((chart rules X theories charts).seedUnit least finished)).val)
    (firstChart_cell rules X theories charts i))

end Ordinal
end
end NatCubical.Glue.Sections.SignatureNativeIndexedCompiledTower
