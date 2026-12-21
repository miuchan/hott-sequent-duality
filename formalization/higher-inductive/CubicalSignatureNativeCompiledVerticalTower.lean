import CubicalSignatureNativeCompiledAttachmentTower
import CubicalSignatureNativePrefixDisplayPresentation
import CubicalSignatureNativePrefixTransfiniteVerticalFree
import CubicalSignatureNativeCheckedPathInputRule

namespace NatCubical.Glue.Sections.SignatureNativeCompiledVerticalTower

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativePrefixExpressions (Shape Morphism fromNative fromNativeMap indices totals external)
open SignatureNativePrefixEndpointTotals (total)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawAttached rawCell rawGuard seedLeg cellLeg)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Algebra)
open SignatureNativePrefixVerticalPathTower
  (signature withClocks ClockBoundary pointObject writtenIso writtenGuardIso written_index written_boundary
    guard_natural boundary_natural)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeGuardRelativeAlgebraMaps (pathInputGuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable (B : Context.{u})

abbrev paths : SignatureNativePrefixPaths.Paths (SignatureNativeGuardedCellModelsPullbacks.nativeCarrier B) :=
  SignatureNativePrefixPaths.native B
abbrev presentation := SignatureNativePrefixDisplayPresentation.native (paths B)
abbrev entry := (presentation B).endpoint
abbrev motion := (presentation B).motions
abbrev input : Shape (paths B) := fromNative (SignatureNativePathInputRule.input B)
abbrev parameter : Morphism (input B) (external (paths B) Clock) :=
  fromNativeMap (SignatureNativePathInputRule.clockProjection B)

abbrev result : Morphism (input B) (indices (paths B)) :=
  fromNativeMap (SignatureNativePathInputRule.resultIndex B)

private abbrev nativeBoundary : Morphism (guardShape (input B) (parameter B) clockGuard) (totals (paths B)) :=
  fromNativeMap (SignatureNativePathInputRule.boundary B)

def boundary : Morphism (guardShape (input B) (parameter B) clockGuard) (total (entry B) (motion B)) :=
  (nativeBoundary B).thenMap (presentation B).pack

private theorem boundary_over :
    (boundary B).thenMap (SignatureNativePrefixEndpointTotals.projection (entry B) (motion B)) =
    (guardInclusion (input B) (parameter B) clockGuard).thenMap (result B) := by
  apply Morphism.ext
  funext X
  exact (congrArg ((nativeBoundary B).map X).thenMap ((presentation B).backward_over X)).trans
    (SignatureNativePathInputRule.boundary_index X)

/-- The compiled constructor accepts a whole vertical proof at the
    independently named index and the original external clock. Its
    checked guard and boundary are the two signed endpoint terms. -/
def rule : Rule (entry B) (motion B) where
  profile := Clock
  input := input B
  parameter := parameter B
  face := clockGuard
  result := result B
  boundary := boundary B
  describes := boundary_over B

variable {B} (X : Model B)

abbrev theory := signature X.index.family.total

/-- The actual compiled seed is the small presentation of the given
    dependent carrier. Its unpacking preserves the result index. -/
def seedUnpack : Move (rawSeed (entry := entry B) X) (pointObject X) :=
  ⟨((presentation B).read X).forward, (presentation B).over X⟩

def seedPack : Move (pointObject X) (rawSeed (entry := entry B) X) :=
  ⟨((presentation B).read X).backward, (presentation B).backward_over X⟩

private theorem pack_unpack : (seedPack X).thenDo (seedUnpack X) = Move.id (pointObject X) :=
  Subtype.ext (Map.equal_of_apply_eq ((presentation B).read X).forward_backward)

private theorem unpack_pack : (seedUnpack X).thenDo (seedPack X) = Move.id (rawSeed (entry := entry B) X) :=
  Subtype.ext (Map.equal_of_apply_eq ((presentation B).read X).backward_forward)

private theorem map_retract {A : Context.{u}} (F : Endofunctor A) {old next : Object A}
    (first : Move old next) (later : Move next old) (inverse : first.thenDo later = Move.id old) :
    (F.map first).thenDo (F.map later) = Move.id (F.obj old) :=
  (F.map_comp first later).symm.trans ((congrArg (fun move => F.map move) inverse).trans (F.map_id old))

/-- The seed comparison is applied to the complete vertical path, leaving
    the clock or signed guard unchanged. -/
def clockIso (Q : Context.{u}) :
    Iso ((withClocks Q).obj (pointObject X)).total ((withClocks Q).obj (rawSeed (entry := entry B) X)).total where
  forward := ((withClocks Q).map (seedPack X)).val
  backward := ((withClocks Q).map (seedUnpack X)).val
  backward_forward point := congrArg (fun move => move.val.apply point)
    (map_retract (withClocks Q) (seedPack X) (seedUnpack X) (pack_unpack X))
  forward_backward point := congrArg (fun move => move.val.apply point)
    (map_retract (withClocks Q) (seedUnpack X) (seedPack X) (unpack_pack X))

private def compose {A D E : Context.{u}} (first : Iso A D) (later : Iso D E) : Iso A E where
  forward := first.forward.thenMap later.forward
  backward := later.backward.thenMap first.backward
  backward_forward point := (congrArg first.backward.apply (later.backward_forward (first.forward.apply point))).trans
    (first.backward_forward point)
  forward_backward point := (congrArg later.forward.apply (first.forward_backward (later.backward.apply point))).trans
    (later.forward_backward point)

def cells : Iso (rawCell (rule B) X).total ((theory X).input.obj (rawSeed (entry := entry B) X)).total :=
  compose (writtenIso X).symm (clockIso X Clock)

def guards : Iso (rawGuard (rule B) X).total ((theory X).guard.obj (rawSeed (entry := entry B) X)).total :=
  compose (writtenGuardIso X).symm (clockIso X ClockBoundary)

private theorem cell_index :
    (cells X).forward.thenMap ((theory X).input.obj (rawSeed (entry := entry B) X)).project =
      (rawCell (rule B) X).project := by
  apply Map.equal_of_apply_eq
  intro d point
  let old := (writtenIso X).backward.apply point
  have preserved := congrArg (fun map => map.apply old) (((withClocks Clock).map (seedPack X)).property)
  have original := congrArg (fun map => map.apply old) (written_index X)
  exact preserved.trans (original.symm.trans (congrArg ((result B).map X).apply ((writtenIso X).forward_backward point)))

private theorem guard_inclusion :
    ((rule B).includeGuard.map X).thenMap (cells X).forward =
      (guards X).forward.thenMap ((theory X).includeGuard (rawSeed (entry := entry B) X)).val := by
  apply Map.equal_of_apply_eq
  intro d point
  let old := (writtenGuardIso X).backward.apply point
  have named : (writtenIso X).backward.apply (((rule B).includeGuard.map X).apply point) =
      (SignatureNativePrefixVerticalPathTower.includeGuard (pointObject X)).val.apply old := rfl
  exact (congrArg (clockIso X Clock).forward.apply named).trans
    (congrArg (fun map => map.apply old) (guard_natural (seedPack X))).symm

private theorem guard_boundary :
    (rule B).boundary.map X = (guards X).forward.thenMap ((theory X).boundary (rawSeed (entry := entry B) X)).val := by
  apply Map.equal_of_apply_eq
  intro d point
  let old := (writtenGuardIso X).backward.apply point
  have actual : ((nativeBoundary B).map X).apply point =
      (SignatureNativePrefixVerticalPathTower.boundary (pointObject X)).val.apply old :=
    (congrArg ((nativeBoundary B).map X).apply ((writtenGuardIso X).forward_backward point)).symm.trans
      (congrArg (fun map => map.apply old) (written_boundary X))
  exact (congrArg (seedPack X).val.apply actual).trans
    (congrArg (fun map => map.apply old) (boundary_natural (seedPack X))).symm

/-- The compiled recursive rule itself determines all five first-stage
    comparisons by its native index, path, clock and signed reads. -/
def firstChart : FirstStageChart (rule B) X (theory X) where
  cells := cells X
  guards := guards X
  result := cell_index X
  onGuard := guard_inclusion X
  onBoundary := guard_boundary X

section Completion

open SignatureNativePrefixRecursiveCellTower.Ordinal (verticalComplete)

variable {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ stage, ∃ later, O.before stage later)

abbrev history := SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.history
  (O := O) (theory X) (firstChart X).stage start

/-- The actual vertical-path completion already supplies both continuity
    proofs by representing and equalizing the original path cubes. -/
abbrev completion : (history X start).Complete :=
  verticalComplete (rawSeed (entry := entry B) X) start noLast

variable {start} (least : ∀ stage, O.atOrBefore start stage)

/-- Read the completed recursive algebra maps, in all cubical ranks,
    on the original compiled seed and guarded attachment. -/
def mappingIso (target : Algebra (theory X)) :
    Iso (StrictMaps (pathInputGuardedAction X.index.family.total).input
      (completion X start noLast).algebra target)
      ((firstChart X).AttachmentCubes (pathInputGuardedAction X.index.family.total) target) :=
  (firstChart X).completionIso (pathInputGuardedAction X.index.family.total) target least (completion X start noLast)

abbrev attachmentUnit : Move (rawAttached (rule B) X) (completion X start noLast).algebra.carrier :=
  (firstChart X).attachmentUnit least (completion X start noLast)

theorem attachmentUnit_seed :
    (seedLeg (rule B) X).thenDo (attachmentUnit X noLast least) =
      (firstChart X).seedUnit least (completion X start noLast) :=
  (firstChart X).attachmentUnit_seed least (completion X start noLast)

theorem attachmentUnit_cell :
    (cellLeg (rule B) X).thenDo (attachmentUnit X noLast least) =
      (firstChart X).cellMove.thenDo ((completion X start noLast).algebra.evaluate
        ((firstChart X).seedUnit least (completion X start noLast))) :=
  (firstChart X).attachmentUnit_cell least (completion X start noLast)

end Completion

section Evaluation

/-- The boundary of the compiled rule is the restriction of the whole
    path evaluator at the original signed clocks. -/
def evaluated : SignatureNativePrefixGuardedEndpoints.Model (rule B) where
  old := X
  value := ((SignatureNativePathInputRule.evaluation B).map X).thenMap (seedPack X).val
  over := (congrArg ((SignatureNativePathInputRule.evaluation B).map X).thenMap (seedPack X).property).trans
    (SignatureNativePathInputRule.evaluation_index X)
  onBoundary := rfl

theorem evaluated_unpack :
    (evaluated X).value.thenMap (seedUnpack X).val = (SignatureNativePathInputRule.evaluation B).map X :=
  Map.equal_of_apply_eq fun point =>
    ((presentation B).read X).forward_backward (((SignatureNativePathInputRule.evaluation B).map X).apply point)

open SignatureNativeMemberPathTraceMaps (pathDomain)
open SignatureNativeDependentSortDisplays (fibrant unpack)
open SignatureNativeCheckedPathInputRule (install install_chart operand evaluated_reads_install)
open SignatureNativePathInputRule (nameInput newestClock)

/-- The compiled evaluator reads every cube of an actual whole proof
    installed in the original checked identity field. At the fresh
    clock the full proof survives. -/
theorem reads_checked_line (host : SignatureKaposiKovacsSyntax.Host.{u})
    (converts : host.identity.converts (pathDomain X.index.family.total).name (pathDomain X.index.family.total).name)
    (line : RelativeMapHomotopy (Map.identityMap X.index.family.total) (fibrant X).family.projection)
    {d : Nat} (point : X.index.family.total.At d) :
    let source := install X line
    let received := nameInput (operand X host converts source (install_chart X line)
      (X.index.family.total.restrict point BoundSides.CubeSub.weaken)) (newestClock d)
    (seedUnpack X).val.apply ((evaluated X).value.apply received) = (unpack X).apply (line.line point) := by
  let received := nameInput (operand X host converts (install X line) (install_chart X line)
    (X.index.family.total.restrict point BoundSides.CubeSub.weaken)) (newestClock d)
  change (seedUnpack X).val.apply ((evaluated X).value.apply received) = _
  have unpacks := congrArg (fun map => map.apply received) (evaluated_unpack X)
  exact unpacks.trans (evaluated_reads_install X host converts line point)

end Evaluation

end
end NatCubical.Glue.Sections.SignatureNativeCompiledVerticalTower
