import CubicalSignatureNativeFullGuardedJAttachment
import CubicalSignatureNativeRelativeKanCompletion

namespace NatCubical.Glue.Sections.SignatureNativeFullGuardedJBoxStep

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (rule resolution presentation proofValue nameGuard chosenGuard decode)
open SignatureNativeFullGuardedJAttachment (carrier projection seed cell retraction retraction_seed retraction_cell replacement_cell_ne_seed)
open SignatureNativePrefixRecursiveCellTower (Object Move StageMap)
open SignatureNativeRelativeKanBoxAlgebras (Fillings readStage algebra fromKan)
open SignatureNativeRelativeKanBoxSignature (firstStage)
open SignatureNativeRelativeKanCompletion (free chosenKan seedUnit lift lift_seed)
open SignatureNativePrefixGuardedCellAttachment (includeGuard)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureBasedSourceReindex (universeRead)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base) (X : P.models.Obj)

abbrev raw : Object ((resolution earlier face).arity.space X) :=
  ⟨carrier earlier face X, projection earlier face X⟩

/-- Attach the simultaneous first round of relative Kan boxes to the
    actual raw free guarded identity, without altering any old cube. -/
def step := firstStage (raw earlier face X)

def fillings : Fillings (step earlier face X).inclusion := readStage (step earlier face X)

theorem added_cell_distinct {d : Nat} (argument : ((resolution earlier face).arity.space X).At d)
    (inactive : ¬ face.Holds (((rule earlier face).parameter.map X).apply argument))
    (prior : ((presentation earlier face).family X).family.total.At d) :
    (step earlier face X).inclusion.val.apply ((cell earlier face X).apply argument) ≠
      (step earlier face X).inclusion.val.apply ((seed earlier face X).apply prior) :=
  replacement_cell_ne_seed earlier face X (step earlier face X).inclusion.val (step earlier face X).preserves
    argument inactive prior

private abbrev original : Object ((resolution earlier face).arity.space X) :=
  ⟨((presentation earlier face).family X).family.total, ((presentation earlier face).family X).family.projection⟩

private def back : Move (raw earlier face X) (original earlier face X) :=
  ⟨(retraction earlier face X).value, Map.equal_of_apply_eq (retraction earlier face X).over⟩

private abbrev target := algebra (X := original earlier face X) (fromKan ((presentation earlier face).family X).kan)

private abbrev interpret := StageMap.firstMap (target earlier face X) (back earlier face X)

/-- Evaluate the new boxed cells in the original compact Kan family,
    extending the exact retraction of the raw attachment. -/
def readStep : Move (step earlier face X).after (original earlier face X) := (interpret earlier face X).after

theorem readStep_seed : ((seed earlier face X).thenMap (step earlier face X).inclusion.val).thenMap
    (readStep earlier face X).val = Map.identityMap _ :=
  (congrArg (seed earlier face X).thenMap (interpret earlier face X).onSeed).trans (retraction_seed earlier face X)

theorem readStep_cell : ((cell earlier face X).thenMap (step earlier face X).inclusion.val).thenMap
    (readStep earlier face X).val = (proofValue earlier face).map X :=
  (congrArg (cell earlier face X).thenMap (interpret earlier face X).onSeed).trans (retraction_cell earlier face X)

/-- The full completion retains the actual raw guarded identity as a
    monic subobject and carries its chosen relative CCHM composition. -/
def completedKan : Kan Cofibrations.original (free (raw earlier face X)).carrier.project :=
  chosenKan (raw earlier face X)

def readCompleted : Move (free (raw earlier face X)).carrier (original earlier face X) :=
  lift (raw earlier face X) (target := target earlier face X) (back earlier face X)

private theorem reads_original : (seedUnit (raw earlier face X)).val.thenMap
    (readCompleted earlier face X).val = (retraction earlier face X).value :=
  lift_seed (raw earlier face X) (target := target earlier face X) (back earlier face X)

theorem readCompleted_cell : ((cell earlier face X).thenMap (seedUnit (raw earlier face X)).val).thenMap
    (readCompleted earlier face X).val = (proofValue earlier face).map X :=
  (congrArg (cell earlier face X).thenMap (reads_original earlier face X)).trans (retraction_cell earlier face X)

variable {annotation : RawTerm} (written : CheckedRefl earlier annotation)

set_option maxHeartbeats 1000000 in
/-- Completing the actual guarded cell retains the original whole
    lexical proof at each canonical guarded probe of the constructor. -/
theorem completed_guard_reads {d : Nat} (cube : ((onFace site face).input.space X).At d) :
    let named := ((nameGuard earlier face).map X).apply ((chosenGuard earlier face X).apply cube)
    (nativeObservation (P := P) X).apply (((decode earlier face).map X).apply
      ((readCompleted earlier face X).val.apply ((seedUnit (raw earlier face X)).val.apply
        ((cell earlier face X).apply ((includeGuard (rule earlier face) X).apply named))))) =
      (universeRead written.code.name).apply
        (((SignatureNativeLocalizedJReflexivity.identity earlier written).proofDecode.apply
          ((SignatureNativeLocalizedJReflexivity.member earlier written).term.name.apply
            (((onFace site face).chart X).apply cube))).2.value) := by
  let named := ((nameGuard earlier face).map X).apply ((chosenGuard earlier face X).apply cube)
  let guardedCell := (cell earlier face X).apply ((includeGuard (rule earlier face) X).apply named)
  have readBack := congrArg (fun map => map.apply guardedCell) (reads_original earlier face X)
  exact (congrArg (fun value => (nativeObservation (P := P) X).apply (((decode earlier face).map X).apply value)) readBack).trans
    (SignatureNativeFullGuardedJAttachment.original_guard_replays earlier face X written cube)

end
end NatCubical.Glue.Sections.SignatureNativeFullGuardedJBoxStep
