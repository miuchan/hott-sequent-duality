import CubicalSignatureBrownPathRows
import CubicalSignatureBrownMappingPathDenominators
import CubicalSignatureCarrierAdjointification

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.KernelPathRows

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model)
open BrownMappingPaths (pathDiagram endpointDiagram constantDiagram CheckedPathRows)
open BrownPathRows (EndpointPairs)
open GuardedRowCoverage (UsesOnly GuardUsesOnly)

universe m u v

section Kernel

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {X D : Diagram.{m,m,m} J}
  (projection : DiagramMap X D) (original : Rows (C := C) sig X)

set_option hygiene false in
local notation "P" => sig.profile C

/-- The output projection is determined by the projected values of
    all inputs of an admitted row. The common diagram carries no
    conditions on its own guards or operation domains. -/
def KernelAligned : Prop :=
  ∀ {op : sig.Operation} (first next : original.Row op),
    (∀ slot, (projection.component _).apply (original.input first slot) =
      (projection.component _).apply (original.input next slot)) →
    (projection.component _).apply (original.output first) =
      (projection.component _).apply (original.output next)

/-- The original rows can be read on the projected carrier. Their
    guards need not be reflected there and fullness is not assumed. -/
def projectedRows : Rows (C := C) sig D where
  Row := original.Row
  input row slot := (projection.component _).apply (original.input row slot)
  output row := (projection.component _).apply (original.output row)

def projectRows : DemandInterpretation.Map original (projectedRows projection original) projection :=
  ⟨id,fun _ _ => rfl,fun _ => rfl⟩

variable (aligned : KernelAligned projection original)

/-- The compatibility condition is precisely the functionality needed
    by the paired-row construction. The projection need not itself
    be a model of the written signature. -/
def pairRows : Rows (C := C) sig (DiagramPullback.diagram projection projection) :=
  DemandInterpretation.Pullback.records (projectRows projection original) (projectRows projection original) aligned

theorem pair_full (written : Presentation sig) (full : Full written original) :
    Full written (pairRows projection original aligned) :=
  ⟨DemandInterpretation.Pullback.full (projectRows projection original) (projectRows projection original)
      aligned full.1 full.1,
    ConsequentLaws.pullback_computes written (projectRows projection original) (projectRows projection original)
      aligned full.2 full.2⟩

variable (geometry : EndpointPairs projection)

def pathRows : Rows (C := C) sig (pathDiagram X) :=
  (geometry.carrierIso projection).transport (pairRows projection original aligned)

theorem path_full (written : Presentation sig) (full : Full written original) :
    Full written (pathRows projection original aligned geometry) :=
  (geometry.carrierIso projection).transport_full _ written (pair_full projection original aligned written full)

def atEnd (side : Bool) :
    DemandInterpretation.Map (pathRows projection original aligned geometry) original (endpointDiagram X side) where
  row row := if side then row.right else row.left
  input row slot := by
    have read := geometry.reads ((pairRows projection original aligned).input row slot) side
    cases side <;> exact read.symm
  output row := by
    have read := geometry.reads ((pairRows projection original aligned).output row) side
    cases side <;> exact read.symm

def atConstant :
    DemandInterpretation.Map original (pathRows projection original aligned geometry) (constantDiagram X) where
  row row := ⟨row,row,fun _ => rfl⟩
  input row slot := geometry.assemble_diagonal projection (original.input row slot)
  output row := geometry.assemble_diagonal projection (original.output row)

theorem path_guard_iff {scope : DemandScope.{m,m,m} J}
    (input : scope.Env (pathDiagram X)) (test : DemandTest (P) scope) :
    test.Holds (pathRows projection original aligned geometry) input ↔
      test.Holds original (input.map (endpointDiagram X false)) ∧
      test.Holds original (input.map (endpointDiagram X true)) :=
  ((geometry.carrierIso projection).holds_iff _ input test).trans
    (DemandInterpretation.Pullback.holds_iff (projectRows projection original) (projectRows projection original) aligned test)

theorem path_evaluation_iff {scope : DemandScope.{m,m,m} J} {i d}
    (input : scope.Env (pathDiagram X)) (term : DemandTerm (P) scope i d)
    (value : ((pathDiagram X).carrier i).At d) :
    DemandTerm.Eval (pathRows projection original aligned geometry) input term value ↔
      DemandTerm.Eval original (input.map (endpointDiagram X false)) term
        (((endpointDiagram X false).component i).apply value) ∧
      DemandTerm.Eval original (input.map (endpointDiagram X true)) term
        (((endpointDiagram X true).component i).apply value) :=
  ((geometry.carrierIso projection).eval_iff _ input term value).trans
    (DemandInterpretation.Pullback.eval_iff (projectRows projection original) (projectRows projection original) aligned term _)

end Kernel

section PrintedModels

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "P" => header.signature.profile C
set_option hygiene false in
local notation "Tests" => ((stage (sortEq := sortEq) covers).written.domains.templates C)

variable {target : Models} {D : Diagram.{m,m,m} J} (projection : DiagramMap target.carrier D)
  (geometry : EndpointPairs projection)

def checked_ofKernel (aligned : KernelAligned projection target.rows) : CheckedPathRows covers target where
  rows := pathRows projection target.rows aligned geometry
  full := path_full projection target.rows aligned geometry _ target.full
  atEnd := atEnd projection target.rows aligned geometry
  reflexive := atConstant projection target.rows aligned geometry
  constantEnds side _ row := by cases side <;> rfl


section Necessity

variable (checked : CheckedPathRows covers target)

set_option hygiene false in
local notation "Paths" => pathDiagram target.carrier
set_option hygiene false in
local notation "End(" side ")" => endpointDiagram target.carrier side

/-- Pairwise lifting is a property of an actual admitted path input
    together with the two original endpoint rows. -/
def LiftsRowsAt (op : header.signature.Operation) : Prop :=
  ∀ (input : ((P).scopeOf op).Env (Paths)) (first next : target.rows.Row op),
    (∀ slot, (input.map (End(false))) slot = target.rows.input first slot) →
    (∀ slot, (input.map (End(true))) slot = target.rows.input next slot) →
    ∃ lifted : checked.rows.Row op, ∀ slot, checked.rows.input lifted slot = input slot

variable {scope : DemandScope.{m,m,m} J} (input : scope.Env (Paths))
  (allowed : header.signature.Operation → Prop)
  (lifted : ∀ op, allowed op → LiftsRowsAt covers checked op)

include lifted

/-- A complete constructor reading at both ends gives a reading
    in the proposed path rows whenever all invoked operations
    already lift actual endpoint rows. -/
theorem lifts_evaluation {i d} (term : DemandTerm (P) scope i d) (support : UsesOnly allowed term) :
    ∀ {first next : (target.carrier.carrier i).At d},
      DemandTerm.Eval target.rows (input.map (End(false))) term first →
      DemandTerm.Eval target.rows (input.map (End(true))) term next →
      ∃ line : ((Paths).carrier i).At d, DemandTerm.Eval checked.rows input term line ∧
        ((End(false)).component i).apply line = first ∧ ((End(true)).component i).apply line = next := by
  induction term with
  | var name =>
    intro first next lower upper
    exact ⟨input name,.var name,TargetEvaluation.inspect target.rows _ lower,
      TargetEvaluation.inspect target.rows _ upper⟩
  | restrict change term ih =>
    intro first next lower upper
    obtain ⟨_, lowerEval, lowerRead⟩ := TargetEvaluation.inspect target.rows _ lower
    obtain ⟨_, upperEval, upperRead⟩ := TargetEvaluation.inspect target.rows _ upper
    obtain ⟨line, pathEval, lowerPath, upperPath⟩ := ih support lowerEval upperEval
    refine ⟨_,.restrict change pathEval, ?_, ?_⟩
    · exact (((End(false)).component _).natural line change).symm.trans
        ((congrArg (fun value => (target.carrier.carrier _).restrict value change) lowerPath).trans lowerRead)
    · exact (((End(true)).component _).natural line change).symm.trans
        ((congrArg (fun value => (target.carrier.carrier _).restrict value change) upperPath).trans upperRead)
  | project change term ih =>
    intro first next lower upper
    obtain ⟨_, lowerEval, lowerRead⟩ := TargetEvaluation.inspect target.rows _ lower
    obtain ⟨_, upperEval, upperRead⟩ := TargetEvaluation.inspect target.rows _ upper
    obtain ⟨line, pathEval, lowerPath, upperPath⟩ := ih support lowerEval upperEval
    refine ⟨_,.project change pathEval, ?_, ?_⟩
    · exact (((End(false)).commutes change line).symm.trans
        ((congrArg (target.carrier.arrow change).apply lowerPath).trans lowerRead))
    · exact (((End(true)).commutes change line).symm.trans
        ((congrArg (target.carrier.arrow change).apply upperPath).trans upperRead))
  | call op arguments ih =>
    intro first next lower upper
    obtain ⟨lowerRow, lowerEval, lowerRead⟩ := TargetEvaluation.inspect target.rows _ lower
    obtain ⟨upperRow, upperEval, upperRead⟩ := TargetEvaluation.inspect target.rows _ upper
    let lines := fun slot => ih slot (support.2 slot) (lowerEval slot) (upperEval slot)
    let argumentsOnPath : ((P).scopeOf op).Env (Paths) := fun slot => Classical.choose (lines slot)
    have reads := fun slot => Classical.choose_spec (lines slot)
    obtain ⟨row, rowReads⟩ := lifted op support.1 argumentsOnPath lowerRow upperRow
      (fun slot => (reads slot).2.1) (fun slot => (reads slot).2.2)
    refine ⟨checked.rows.output row,.call arguments row ?_,?_⟩
    · intro slot
      rw [rowReads slot]
      exact (reads slot).1
    · have exactEnd (side : Bool) (original : target.rows.Row op)
          (correct : ∀ slot, (argumentsOnPath.map (End(side))) slot = target.rows.input original slot) :
          ((End(side)).component _).apply (checked.rows.output row) = target.rows.output original :=
        ((checked.atEnd side).output row).symm.trans (target.full.1.functional ((checked.atEnd side).row row) original
          (fun slot => ((checked.atEnd side).input row slot).trans
            ((congrArg ((End(side)).component _).apply (rowReads slot)).trans (correct slot))))
      exact ⟨(exactEnd false lowerRow (fun slot => (reads slot).2.1)).trans lowerRead,
        (exactEnd true upperRow (fun slot => (reads slot).2.2)).trans upperRead⟩

include geometry in
/-- Endpoint detection turns equality of both readings into literal
    equality of path cubes. The guard is proved at the full input. -/
theorem lifts_guard (test : DemandTest (P) scope) (support : GuardUsesOnly allowed test)
    (lower : test.Holds target.rows (input.map (End(false))))
    (upper : test.Holds target.rows (input.map (End(true)))) : test.Holds checked.rows input := by
  cases test with
  | defined term =>
    obtain ⟨_,bottom⟩ := lower
    obtain ⟨_,top⟩ := upper
    obtain ⟨_,evaluation,_,_⟩ := lifts_evaluation covers checked input allowed lifted term support bottom top
    exact ⟨_,evaluation⟩
  | equal first next =>
    obtain ⟨_,firstLower,nextLower⟩ := lower
    obtain ⟨_,firstUpper,nextUpper⟩ := upper
    obtain ⟨firstLine,firstEval,firstAtLower,firstAtUpper⟩ :=
      lifts_evaluation covers checked input allowed lifted first support.1 firstLower firstUpper
    obtain ⟨nextLine,nextEval,nextAtLower,nextAtUpper⟩ :=
      lifts_evaluation covers checked input allowed lifted next support.2 nextLower nextUpper
    have same : firstLine = nextLine := geometry.detect fun side => by
      cases side
      · exact firstAtLower.trans nextAtLower.symm
      · exact firstAtUpper.trans nextAtUpper.symm
    exact ⟨firstLine,firstEval,same.symm ▸ nextEval⟩

omit lifted

/-- The dependency relation is imposed only on the operations called
    by the written guards. Constructor argument dimensions can vary
    arbitrarily; the order does not synchronize their cubes. -/
structure GuardOrder where
  earlier : header.signature.Operation → header.signature.Operation → Prop
  ordered : WellFounded earlier
  checks : ∀ op guard, GuardUsesOnly (fun called => earlier called op) ((Tests).test op guard)

variable (ordering : GuardOrder (sortEq := sortEq) covers)

include geometry ordering in
/-- Every guarded path tuple with admitted endpoint rows is admitted
    in any full model on the literal path carriers. -/
theorem all_rows_lift (op : header.signature.Operation) : LiftsRowsAt covers checked op := by
  induction op using ordering.ordered.induction with
  | h op prior =>
    intro input first next lower upper
    apply checked.full.1.eligible input
    intro guard
    let test := (Tests).test op guard
    have low : test.Holds target.rows (input.map (End(false))) :=
      (congrArg (test.Holds target.rows) (funext lower).symm).mp (target.full.1.reverse first guard)
    have high : test.Holds target.rows (input.map (End(true))) :=
      (congrArg (test.Holds target.rows) (funext upper).symm).mp (target.full.1.reverse next guard)
    exact lifts_guard covers projection geometry checked input (fun called => ordering.earlier called op) prior
      test (ordering.checks op guard) low high

include geometry checked ordering in
/-- Compatibility of projected outputs is forced by the actual
    path interpretation under the stated guard dependency order. -/
theorem kernel_necessary : KernelAligned projection target.rows := by
  intro op first next compatible
  let pair (slot : (P).Slot op) :=
    (⟨(target.rows.input first slot,target.rows.input next slot),(compatible slot).symm⟩ :
      ((DiagramPullback.diagram projection projection).carrier _).At _)
  let input : ((P).scopeOf op).Env (Paths) := fun slot => geometry.assemble (pair slot)
  have lower : ∀ slot, (input.map (End(false))) slot = target.rows.input first slot :=
    fun slot => geometry.reads (pair slot) false
  have upper : ∀ slot, (input.map (End(true))) slot = target.rows.input next slot :=
    fun slot => geometry.reads (pair slot) true
  obtain ⟨row,reads⟩ := all_rows_lift covers projection geometry checked ordering op input first next lower upper
  have exactOutput (side : Bool) (selected : target.rows.Row op)
      (agrees : ∀ slot, (input.map (End(side))) slot = target.rows.input selected slot) :
      ((End(side)).component _).apply (checked.rows.output row) = target.rows.output selected :=
    ((checked.atEnd side).output row).symm.trans (target.full.1.functional _ _ (fun slot =>
      ((checked.atEnd side).input row slot).trans
        ((congrArg ((End(side)).component _).apply (reads slot)).trans (agrees slot))))
  exact (congrArg (projection.component _).apply (exactOutput false first lower)).symm.trans
    ((geometry.compatible (checked.rows.output row)).symm.trans
      (congrArg (projection.component _).apply (exactOutput true next upper)))

end Necessity

include geometry in
/-- Within the endpoint-detected geometry and well-founded guarded
    signatures, projected row functionality is an exact criterion
    for full strict path rows. -/
theorem checked_iff_kernel (ordering : GuardOrder (sortEq := sortEq) covers) :
    Nonempty (CheckedPathRows covers target) ↔ KernelAligned projection target.rows :=
  ⟨fun ⟨checked⟩ => kernel_necessary covers projection geometry checked ordering,
    fun aligned => ⟨checked_ofKernel covers projection geometry aligned⟩⟩


section MappingPathCoverage

open RoofLocalization (Strict Functor Inverse)
open ComponentRoofNerves (CoversRows)
open BrownWellFoundedMatching (RootedChart matchingCone)
open GuardedRoofComposition (Denominator)

set_option hygiene false in
local notation "Cat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Faces" => Cofibrations.original

variable {source : Models} (arrow : (Cat).Hom source target)
  (aligned : KernelAligned projection target.rows)

set_option hygiene false in
local notation "Checked" => checked_ofKernel covers projection geometry aligned

/-- Coverage of a target constructor only asks for agreement of
    its admitted inputs after applying the carrier projection. -/
def ProjectedCoverage : Prop :=
  ∀ {op : header.signature.Operation} (row : target.rows.Row op), ∃ original : source.rows.Row op,
    ∀ slot, (projection.component _).apply ((arrow.carrier.component _).apply (source.rows.input original slot)) =
      (projection.component _).apply (target.rows.input row slot)

/-- A path witnesses the comparison of the projected input tuples.
    The upper row is the actual supplied target row, including its
    original witness and consequent laws. -/
theorem right_hits_literal_row (coverage : ProjectedCoverage covers projection arrow)
    {op : header.signature.Operation} (row : target.rows.Row op) :
    ∃ lifted : ((Checked).mappingPath covers arrow).rows.Row op,
      ((Checked).value covers arrow).rows.row lifted = row := by
  obtain ⟨original,matchInputs⟩ := coverage row
  let line : (Checked).rows.Row op :=
    ⟨arrow.rows.row original,row,fun slot =>
      (congrArg (projection.component _).apply (arrow.rows.input original slot)).trans (matchInputs slot)⟩
  let paired : ((Checked).mappingPath covers arrow).rows.Row op :=
    ⟨original,line,fun slot =>
      (arrow.rows.input original slot).symm.trans (((Checked).atEnd false).input line slot)⟩
  exact ⟨paired,rfl⟩

theorem right_coverage_iff :
    CoversRows covers ((Checked).value covers arrow) ↔ ProjectedCoverage covers projection arrow := by
  constructor
  · intro coversRight op row
    obtain ⟨paired,exactInputs⟩ := coversRight row
    refine ⟨paired.left,fun slot => ?_⟩
    have first := (paired.agrees slot).trans (((Checked).atEnd false).input paired.right slot).symm
    have upper : target.rows.input paired.right.right slot = target.rows.input row slot := exactInputs slot
    exact (congrArg (projection.component _).apply first).trans
      ((paired.right.agrees slot).trans (congrArg (projection.component _).apply upper))
  · intro checkedCoverage op row
    obtain ⟨actual,exactRow⟩ := right_hits_literal_row covers projection geometry arrow aligned checkedCoverage row
    exact ⟨actual,fun slot => congrArg (fun value => target.rows.input value slot) exactRow⟩

/-- A carrier homotopy-fibre extension now promotes a strict map
    whose admitted tuples cover the projected inputs. The strict
    mapping path supplies both guarded denominator legs. -/
noncomputable def inverseInOfProjectedCoverage
    {E : SortCategory.{u,v}} (F : Functor (Cat) E)
    (inverts : ∀ {a b : Models} (map : (Cat).Hom a b), Denominator covers map → Inverse (F.map map))
    (charts : ∀ sort, RootedChart J sort)
    (kan : ∀ sort (node : (charts sort).shape.Node), Kan Faces (matchingCone (charts sort).shape target.carrier node))
    (extension : ∀ sort, BrownMappingPathDenominators.CarrierExtension covers arrow sort)
    (coverage : ProjectedCoverage covers projection arrow) : Inverse (F.map arrow) :=
  BrownMappingPathDenominators.inverseInOfRightDenominator covers (Checked) arrow F inverts charts kan
    ⟨⟨BrownMappingPathDenominators.strictRightUniform covers (Checked) arrow extension⟩,
      (right_coverage_iff covers projection geometry arrow aligned).mpr coverage⟩

open BrownMappingPathDenominators (CarrierKan)
open CarrierAdjointification (WeakInverse)

/-- For the model generated from the actual projected rows, both
conditions on the mapping-path right leg can be read on the original
arrow. No full algebra on the projection target is supplied. -/
theorem rightDenominator_iff_projectedWeakInverse
    (sourceKan : ∀ sort, CarrierKan (source.carrier.carrier sort))
    (targetKan : ∀ sort, CarrierKan (target.carrier.carrier sort)) :
    Denominator covers ((Checked).value covers arrow) ↔
      (∀ sort, Nonempty (WeakInverse (arrow.carrier.component sort))) ∧ ProjectedCoverage covers projection arrow :=
  (CarrierAdjointification.strictRightDenominator_iff_weakInverse covers (Checked) arrow sourceKan targetKan).trans
    (and_congr Iff.rfl (right_coverage_iff covers projection geometry arrow aligned))

/-- Ordinary finite carrier homotopies and projected row coverage
suffice for the explicit strict inverse after guarded localization. -/
noncomputable def inverseInOfProjectedWeakInverse
    {E : SortCategory.{u,v}} (F : Functor (Cat) E)
    (inverts : ∀ {a b : Models} (map : (Cat).Hom a b), Denominator covers map → Inverse (F.map map))
    (charts : ∀ sort, RootedChart J sort)
    (kan : ∀ sort (node : (charts sort).shape.Node), Kan Faces (matchingCone (charts sort).shape target.carrier node))
    (sourceKan : ∀ sort, CarrierKan (source.carrier.carrier sort))
    (targetKan : ∀ sort, CarrierKan (target.carrier.carrier sort))
    (inverse : ∀ sort, WeakInverse (arrow.carrier.component sort))
    (coverage : ProjectedCoverage covers projection arrow) : Inverse (F.map arrow) :=
  inverseInOfProjectedCoverage covers projection geometry arrow aligned F inverts charts kan
    (fun sort => ((inverse sort).compress (sourceKan sort) (targetKan sort)).extension (sourceKan sort) (targetKan sort))
    coverage

end MappingPathCoverage

end PrintedModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.KernelPathRows
