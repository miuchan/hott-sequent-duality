import CubicalSignatureAdaptiveCoverDerivedElimination

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.AdaptiveCoverRefinement

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence
open DeclarativeRaw.Named (Names)
open BoundSides (CubeSub)
open AppendConstruction
open RawPrefixRecovery.Models (Rows Full)
open OrderedUnion.CoherentRows (rowData data_ext)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table} {body : Body (J := J) table}
  {I K L : Type m} {firstParts : I → Prefix (C := C) header body}
  {nextParts : K → Prefix (C := C) header body} {fineParts : L → Prefix (C := C) header body}
  (firstCover : Cover header body firstParts) (nextCover : Cover header body nextParts)
  {X : Diagram.{m,m,m} J}
  (first : MatchingRows (parts := firstParts) X) (next : MatchingRows (parts := nextParts) X)

set_option hygiene false in
local notation "Written(" cover ")" => (stage (sortEq := sortEq) cover).written
set_option hygiene false in
local notation "Base(" cover "," seed ")" => free (sortEq := sortEq) cover seed
set_option hygiene false in
local notation "Records(" cover "," seed ")" => freeRows (sortEq := sortEq) cover seed
set_option hygiene false in
local notation "Unit(" cover "," seed ")" => unit (sortEq := sortEq) cover seed

/-- Agreement is tested at each operation lying in both specified
prefixes, with its original external choice and exact row witnesses. -/
abbrev Matching : Prop :=
  ∀ (i : I) (k : K) (op : header.signature.Operation)
    (inFirst : (firstParts i).visible op.1) (inNext : (nextParts k).visible op.1),
    rowData (first.atPiece i) (atLocal (parts := firstParts) i op inFirst) =
      rowData (next.atPiece k) (atLocal (parts := nextParts) k op inNext)

private theorem visible {N : Type m} {pieces : N → Prefix (C := C) header body} (covered : Cover header body pieces)
    (op : header.signature.Operation) :
    ∃ i, (pieces i).visible op.1 := by
  obtain ⟨i,⟨⟨label,present⟩,choice⟩,same⟩ := covered.operation op
  exact ⟨i,(congrArg Sigma.fst same) ▸ present⟩

private theorem reads_glued {N : Type m} {pieces : N → Prefix (C := C) header body} (covered : Cover header body pieces)
    (family : MatchingRows (parts := pieces) X) (i : N)
    (op : header.signature.Operation) (present : (pieces i).visible op.1) :
    rowData (family.glue covered) op = rowData (family.atPiece i) (atLocal (parts := pieces) i op present) :=
  congrArg (fun rows => rowData rows (atLocal (parts := pieces) i op present))
    (family.restrict_glue covered i)

theorem glue_eq_iff :
    first.glue firstCover = next.glue nextCover ↔ Matching first next := by
  constructor
  · intro same i k op onFirst onNext
    exact (reads_glued firstCover first i op onFirst).symm.trans
      ((congrArg (fun rows => rowData rows op) same).trans (reads_glued nextCover next k op onNext))
  · intro agrees
    apply data_ext
    intro op
    obtain ⟨i,onFirst⟩ := visible firstCover op
    obtain ⟨k,onNext⟩ := visible nextCover op
    exact (reads_glued firstCover first i op onFirst).trans
      ((agrees i k op onFirst onNext).trans (reads_glued nextCover next k op onNext).symm)

/-- Each independently checked fine piece is contained in chosen
pieces of both original covers. -/
structure CommonRefinement (firstParts : I → Prefix (C := C) header body)
    (nextParts : K → Prefix (C := C) header body) (fineParts : L → Prefix (C := C) header body) where
  firstChoice : L → I
  nextChoice : L → K
  visibleFirst : ∀ level root, (fineParts level).visible root → (firstParts (firstChoice level)).visible root
  visibleNext : ∀ level root, (fineParts level).visible root → (nextParts (nextChoice level)).visible root

theorem glue_eq_of_common_refinement (fineCover : Cover header body fineParts)
    (refinement : CommonRefinement firstParts nextParts fineParts)
    (fine : MatchingRows (parts := fineParts) X)
    (readsFirst : ∀ level op (present : (fineParts level).visible op.1),
      rowData (fine.atPiece level) (atLocal (parts := fineParts) level op present) =
        rowData (first.atPiece (refinement.firstChoice level))
          (atLocal (parts := firstParts) (refinement.firstChoice level) op (refinement.visibleFirst level op.1 present)))
    (readsNext : ∀ level op (present : (fineParts level).visible op.1),
      rowData (fine.atPiece level) (atLocal (parts := fineParts) level op present) =
        rowData (next.atPiece (refinement.nextChoice level))
          (atLocal (parts := nextParts) (refinement.nextChoice level) op (refinement.visibleNext level op.1 present))) :
    first.glue firstCover = fine.glue fineCover ∧ next.glue nextCover = fine.glue fineCover := by
  constructor
  · apply data_ext
    intro op
    obtain ⟨level,present⟩ := visible fineCover op
    exact (reads_glued firstCover first (refinement.firstChoice level) op (refinement.visibleFirst level op.1 present)).trans
      ((readsFirst level op present).symm.trans (reads_glued fineCover fine level op present).symm)
  · apply data_ext
    intro op
    obtain ⟨level,present⟩ := visible fineCover op
    exact (reads_glued nextCover next (refinement.nextChoice level) op (refinement.visibleNext level op.1 present)).trans
      ((readsNext level op present).symm.trans (reads_glued fineCover fine level op present).symm)


theorem written_eq : Written(firstCover) = Written(nextCover) := by
  let asStage (compiled : AdaptiveSequential.Compiled C sorts sortEq body) :
      AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq :=
    ⟨Root,Label,table,body,compiled⟩
  have inspect {first next : AdaptiveSequential.Compiled C sorts sortEq body}
      (same : first = next) : HEq (asStage first).written (asStage next).written := by
    cases same
    rfl
  exact eq_of_heq (inspect (compiler_independent firstCover nextCover))

structure Completion (X : Diagram.{m,m,m} J) where
  carrier : Diagram.{m,m,m} J
  rows : Rows (C := C) header.signature carrier
  unit : DiagramMap X carrier

namespace Completion


noncomputable def form (written : Signature.Presentation header.signature)
    (assigned : Rows (C := C) header.signature X) : Completion (C := C) (header := header) X :=
  ⟨RelativeModel.Free written assigned,RelativeModel.rows written assigned,RelativeModel.unit written assigned⟩

/-- A strict comparison retains the actual witness maps as well as
its inverse diagram maps over the original assigned seed. -/
structure Comparison (first next : Completion (C := C) (header := header) X) where
  forward : DiagramMap first.carrier next.carrier
  backward : DiagramMap next.carrier first.carrier
  forwardRows : DemandInterpretation.Map first.rows next.rows forward
  backwardRows : DemandInterpretation.Map next.rows first.rows backward
  forwardUnit : composeMap first.unit forward = next.unit
  backwardUnit : composeMap next.unit backward = first.unit
  leftInverse : composeMap forward backward = RowImage.identity first.carrier

  rightInverse : composeMap backward forward = RowImage.identity next.carrier
  leftRowsInverse : RowImage.Strict.thenMap ⟨forward,forwardRows⟩ ⟨backward,backwardRows⟩ = RowImage.Strict.id first.rows
  rightRowsInverse : RowImage.Strict.thenMap ⟨backward,backwardRows⟩ ⟨forward,forwardRows⟩ = RowImage.Strict.id next.rows

def Comparison.strictMap {first next : Completion (C := C) (header := header) X} (comparison : Comparison first next) :
    RowImage.Strict first.rows next.rows :=
  ⟨comparison.forward,comparison.forwardRows⟩

def change {first next : Completion (C := C) (header := header) X} (same : first = next) : Comparison first next := by
  cases same
  exact ⟨RowImage.identity first.carrier,RowImage.identity first.carrier,
    (RowImage.Strict.id first.rows).2,(RowImage.Strict.id first.rows).2,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem change_compose {first middle next : Completion (C := C) (header := header) X}
    (step : first = middle) (last : middle = next) :
    composeMap (Completion.change step).forward (Completion.change last).forward =
      (Completion.change (step.trans last)).forward := by
  cases step
  cases last
  rfl

theorem change_strict_compose {first middle next : Completion (C := C) (header := header) X}
    (step : first = middle) (last : middle = next) :
    (Completion.change step).strictMap.thenMap (Completion.change last).strictMap =
      (Completion.change (step.trans last)).strictMap := by
  cases step
  cases last
  rfl


end Completion

set_option hygiene false in
local notation "CompletionAt(" cover "," seed ")" => Completion.form (Written(cover)) ((seed).glue (cover))

theorem completion_eq (same : first.glue firstCover = next.glue nextCover) :
    CompletionAt(firstCover,first) = CompletionAt(nextCover,next) :=
  (congrArg (fun written => Completion.form written (first.glue firstCover)) (written_eq firstCover nextCover)).trans
    (congrArg (Completion.form (Written(nextCover))) same)

noncomputable def compare (same : first.glue firstCover = next.glue nextCover) :
    Completion.Comparison (CompletionAt(firstCover,first)) (CompletionAt(nextCover,next)) :=
  Completion.change (completion_eq firstCover nextCover first next same)

theorem compare_coherent (fineCover : Cover header body fineParts) (fine : MatchingRows (parts := fineParts) X)
    (one : first.glue firstCover = next.glue nextCover) (two : next.glue nextCover = fine.glue fineCover) :
    composeMap (compare (sortEq := sortEq) firstCover nextCover first next one).forward
      (compare (sortEq := sortEq) nextCover fineCover next fine two).forward =
    (compare (sortEq := sortEq) firstCover fineCover first fine (one.trans two)).forward :=
  Completion.change_compose (completion_eq firstCover nextCover first next one) (completion_eq nextCover fineCover next fine two)



private theorem original_unit_compares
    {firstWritten nextWritten : Signature.Presentation header.signature}
    {firstRows nextRows : Rows (C := C) header.signature X}
    (sameWritten : firstWritten = nextWritten) (sameRows : firstRows = nextRows) :
    let equal := (congrArg (fun written => Completion.form written firstRows) sameWritten).trans
      (congrArg (Completion.form nextWritten) sameRows)
    HEq
      (RowImage.Strict.thenMap
        (⟨RelativeModel.unit firstWritten firstRows,RelativeModel.unitRows firstWritten firstRows⟩ :
          RowImage.Strict firstRows (Completion.form firstWritten firstRows).rows)
        (Completion.change equal).strictMap)
      (⟨RelativeModel.unit nextWritten nextRows,RelativeModel.unitRows nextWritten nextRows⟩ :
        RowImage.Strict nextRows (Completion.form nextWritten nextRows).rows) := by
  cases sameWritten
  cases sameRows
  rfl

/-- The canonical comparison preserves the actual assigned seed-row
function under the cover comparison, including duplicate witnesses. -/
theorem compare_original_unit (same : first.glue firstCover = next.glue nextCover) :
    HEq
      (RowImage.Strict.thenMap
        (⟨Unit(firstCover,first),RelativeModel.unitRows (Written(firstCover)) (first.glue firstCover)⟩ :
          RowImage.Strict (first.glue firstCover) (Records(firstCover,first)))
        (compare firstCover nextCover first next same).strictMap)
      (⟨Unit(nextCover,next),RelativeModel.unitRows (Written(nextCover)) (next.glue nextCover)⟩ :
        RowImage.Strict (next.glue nextCover) (Records(nextCover,next))) :=
  original_unit_compares (written_eq firstCover nextCover) same

/-- Completing through any two covers composes on the actual strict
row maps, even when the seed and completion carry duplicate rows. -/
theorem compare_strict_coherent (fineCover : Cover header body fineParts) (fine : MatchingRows (parts := fineParts) X)
    (one : first.glue firstCover = next.glue nextCover) (two : next.glue nextCover = fine.glue fineCover) :
    (compare (sortEq := sortEq) firstCover nextCover first next one).strictMap.thenMap
      (compare (sortEq := sortEq) nextCover fineCover next fine two).strictMap =
    (compare (sortEq := sortEq) firstCover fineCover first fine (one.trans two)).strictMap :=
  Completion.change_strict_compose (completion_eq firstCover nextCover first next one)
    (completion_eq nextCover fineCover next fine two)

private theorem law_relabel {first next : Signature.Presentation header.signature}
    (same : first = next) {i d} (law : first.Law i d) :
    next.equation (cast (congrArg (fun written => written.Law i d) same) law) = first.equation law := by
  cases same
  rfl

/-- The compiler comparison retains each exact typed equation,
including the selected index and both signed higher endpoints. -/
theorem written_law_eq {i d} (law : (Written(firstCover)).Law i d) :
    ∃ transported : (Written(nextCover)).Law i d,
      (Written(nextCover)).equation transported = (Written(firstCover)).equation law :=
  ⟨cast (congrArg (fun written : Signature.Presentation header.signature => written.Law i d) (written_eq firstCover nextCover)) law,
    law_relabel (written_eq firstCover nextCover) law⟩


section DisplayedTransport


variable (same : first.glue firstCover = next.glue nextCover)
  (comparison : Completion.Comparison (CompletionAt(firstCover,first)) (CompletionAt(nextCover,next)))
  (display : AdaptiveCoverRelativeElimination.Displayed firstCover (sortEq := sortEq) first)

set_option hygiene false in
local notation "Change" => comparison
set_option hygiene false in
local notation "TableRows" => display.rows.glue firstCover

private theorem total_full_next : Full (Written(nextCover)) (TableRows) :=
  (written_eq firstCover nextCover) ▸ display.glued_full

private noncomputable def originalLiftRows :
    DemandInterpretation.Map (next.glue nextCover) (TableRows) display.originalLift :=
  same ▸ (AdaptiveCoverDerivedElimination.displayedFull firstCover first display).unit.2

/-- Reuse the same total diagram and its exact complete row table on
the independently accepted cover. The projection changes by the
strict, seed-preserving comparison of the free unions. -/
noncomputable def reCover : AdaptiveCoverRelativeElimination.Displayed nextCover (sortEq := sortEq) next where
  carrier := display.carrier
  rows := MatchingRows.restrict (TableRows)
  full := (full_iff nextCover (TableRows)).mp (total_full_next firstCover nextCover first display)
  projection := composeMap display.projection (Change).forward
  projectionRows level := restrictMap (parts := nextParts) level (composeRows display.gluedProjection (Change).forwardRows)
  originalLift := display.originalLift
  originalLiftRows level := by
    have carries := restrictMap (parts := nextParts) level (originalLiftRows firstCover nextCover first next same display)
    exact (next.restrict_glue nextCover level) ▸ carries

  overOriginal := by
    let iso := (Change)
    have initial : composeMap display.originalLift (composeMap display.projection iso.forward) =
        composeMap (Unit(firstCover,first)) iso.forward :=
      congrArg (fun map : DiagramMap X (Base(firstCover,first)) => composeMap map iso.forward) display.overOriginal
    exact initial.trans iso.forwardUnit

set_option hygiene false in
local notation "Refined" => reCover firstCover nextCover first next same comparison display

theorem reCover_glued :
    (Refined).rows.glue nextCover = (TableRows) :=
  MatchingRows.glue_restrict nextCover (TableRows)

theorem reCover_section :
    (Refined).sectionMap = composeMap (Change).backward display.sectionMap := by
  apply Eq.symm
  apply (Refined).section_unique
  · intro level
    exact ⟨restrictMap (parts := nextParts) level (composeRows (Change).backwardRows display.gluedSection)⟩
  · exact (congrArg (fun map => composeMap map display.sectionMap) (Change).backwardUnit).trans display.section_seed

theorem transport_section :

    composeMap (Change).forward (Refined).sectionMap = display.sectionMap :=
  (congrArg (composeMap (Change).forward) (reCover_section firstCover nextCover first next same comparison display)).trans
    (congrArg (fun map => composeMap map display.sectionMap) (Change).leftInverse)

/-- The fibre map preserves the actual element in the original
displayed total diagram; its index is changed by the comparison. -/
def forwardFibre {i d} {point : ((Base(firstCover,first)).carrier i).At d}
    (value : SplitMotive.Fibre display.projection point) :
    SplitMotive.Fibre (Refined).projection (((Change).forward.component i).apply point) :=
  ⟨value.val,congrArg ((Change).forward.component i).apply value.property⟩

private theorem forward_injective {i d} {firstPoint nextPoint : ((Base(firstCover,first)).carrier i).At d}
    (samePoint : ((Change).forward.component i).apply firstPoint = ((Change).forward.component i).apply nextPoint) :
    firstPoint = nextPoint := by
  have backFirst := congrArg (fun map => (map.component i).apply firstPoint) (Change).leftInverse
  have backNext := congrArg (fun map => (map.component i).apply nextPoint) (Change).leftInverse
  exact backFirst.symm.trans ((congrArg ((Change).backward.component i).apply samePoint).trans backNext)

def backwardFibre {i d} {point : ((Base(firstCover,first)).carrier i).At d}
    (value : SplitMotive.Fibre (Refined).projection (((Change).forward.component i).apply point)) :
    SplitMotive.Fibre display.projection point :=
  ⟨value.val,forward_injective firstCover nextCover first next comparison value.property⟩

theorem forward_backward_fibre {i d} {point : ((Base(firstCover,first)).carrier i).At d}
    (value : SplitMotive.Fibre display.projection point) :
    backwardFibre firstCover nextCover first next same comparison display (forwardFibre firstCover nextCover first next same comparison display value) =
      value :=
  Subtype.ext rfl

theorem backward_forward_fibre {i d} {point : ((Base(firstCover,first)).carrier i).At d}
    (value : SplitMotive.Fibre (Refined).projection (((Change).forward.component i).apply point)) :
    forwardFibre firstCover nextCover first next same comparison display (backwardFibre firstCover nextCover first next same comparison display value) =
      value :=
  Subtype.ext rfl


private theorem changing_fibre {Y Z : Diagram.{m,m,m} J} {projection : DiagramMap Y Z}
    {i d} {one two : (Z.carrier i).At d} (samePoint : one = two)
    {first : SplitMotive.Fibre projection one} {next : SplitMotive.Fibre projection two}
    (sameValue : first.val = next.val) : HEq first next := by
  cases samePoint
  exact heq_of_eq (Subtype.ext sameValue)

theorem forward_fibre_restrict {i d e} {point : ((Base(firstCover,first)).carrier i).At d}
    (value : SplitMotive.Fibre display.projection point) (sub : CubeSub d e) :
    HEq
      (forwardFibre firstCover nextCover first next same comparison display
        ((SplitMotive.ofMap display.projection).family i |>.restrict value sub))
      ((SplitMotive.ofMap (Refined).projection).family i |>.restrict
        (forwardFibre firstCover nextCover first next same comparison display value) sub) :=
  changing_fibre (((Change).forward.component i).natural point sub).symm rfl

theorem forward_fibre_project {i k d} (arrow : J.Hom i k) {point : ((Base(firstCover,first)).carrier i).At d}
    (value : SplitMotive.Fibre display.projection point) :
    HEq (forwardFibre firstCover nextCover first next same comparison display
      ((SplitMotive.ofMap display.projection).lift arrow value))
      ((SplitMotive.ofMap (Refined).projection).lift arrow
        (forwardFibre firstCover nextCover first next same comparison display value)) :=
  changing_fibre ((Change).forward.commutes arrow point).symm rfl

/-- The elimination generated independently using the next prefix
cover has the same dependent fibre values under the strict comparison. -/
theorem transport_elimination_value {i d} (point : ((Base(firstCover,first)).carrier i).At d) :
    forwardFibre firstCover nextCover first next same comparison display (display.eliminate.value point) =
      (Refined).eliminate.value (((Change).forward.component i).apply point) :=
  Subtype.ext (congrArg (fun map => (map.component i).apply point)
    (transport_section firstCover nextCover first next same comparison display)).symm

/-- The derived cocycle contraction selects the same carrier map
after the cover comparison. -/
theorem transport_derived_center :
    composeMap (Change).forward
      (AdaptiveCoverDerivedElimination.initialMap nextCover next
        (AdaptiveCoverDerivedElimination.displayedSeparated nextCover next (Refined))).val.carrier =
      (AdaptiveCoverDerivedElimination.initialMap firstCover first

        (AdaptiveCoverDerivedElimination.displayedSeparated firstCover first display)).val.carrier :=
  (congrArg (composeMap (Change).forward)
    (AdaptiveCoverDerivedElimination.center_is_local_elimination nextCover next (Refined))).trans
    ((transport_section firstCover nextCover first next same comparison display).trans
      (AdaptiveCoverDerivedElimination.center_is_local_elimination firstCover first display).symm)

/-- Any typed global evaluation, including a substituted written
computation, has exactly the same value in the old and new total
row tables under transport of the section environment. -/
theorem transport_global_evaluation_iff {scope : DemandScope.{m,m,m} J}
    (env : scope.Env (Base(firstCover,first))) {i d}
    (term : DemandTerm (header.signature.profile C) scope i d)
    (value : (display.carrier.carrier i).At d) :
    DemandTerm.Eval ((Refined).rows.glue nextCover) ((env.map (Change).forward).map (Refined).sectionMap) term value ↔
      DemandTerm.Eval (TableRows) (env.map display.sectionMap) term value := by
  have envEq : (env.map (Change).forward).map (Refined).sectionMap = env.map display.sectionMap :=
    congrArg (fun map => env.map map) (transport_section firstCover nextCover first next same comparison display)
  rw [reCover_glued firstCover nextCover first next same comparison display,envEq]
  exact Iff.rfl


/-- In the new cover's section environment, every written index and
higher endpoint law computes at the original observed total row
after simultaneous substitution of typed arguments. -/
theorem transport_written_observation {i d} (law : (Written(firstCover)).Law i d)
    (row : (Records(firstCover,first)).Row ((Written(firstCover)).equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (Base(firstCover,first)))
    (entries : Code.Substitution header.signature (header.signature.head ((Written(firstCover)).equation law).op).inputs.scope scope)
    (evaluate : ∀ slot, DemandTerm.Eval (Records(firstCover,first)) env
      ((entries slot).lower C) ((Records(firstCover,first)).input row slot)) :
    let eq := (Written(firstCover)).equation law
    DemandTerm.Eval ((Refined).rows.glue nextCover) ((env.map (Change).forward).map (Refined).sectionMap)
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe ((TableRows).output (display.gluedSection.row row))) := by
  let eq := (Written(firstCover)).equation law
  let originalValue := (eq.lower C).observe ((Records(firstCover,first)).output row)
  have full : Full (Written(firstCover)) (Records(firstCover,first)) := free_full firstCover first
  have evaluated := (Code.substitution_evaluates_iff (Records(firstCover,first)) full.1.functional entries
    eq.result evaluate originalValue).mpr (full.2 law row)
  have moved := evaluated.map display.gluedSection
  have observed : (eq.lower C).observe ((TableRows).output (display.gluedSection.row row)) =
      (display.sectionMap.component i).apply originalValue :=
    (congrArg (eq.lower C).observe (display.gluedSection.output row)).trans
      ((eq.lower C).observe_map display.sectionMap ((Records(firstCover,first)).output row))
  apply (transport_global_evaluation_iff firstCover nextCover first next same comparison display env
    ((eq.result.substitute entries).lower C) ((eq.lower C).observe ((TableRows).output (display.gluedSection.row row)))).mpr
  exact observed.symm ▸ moved

/-- Specializing the transport to the canonical strict comparison
requires only literal agreement of the original assignments. -/
noncomputable def reCoverCanonical : AdaptiveCoverRelativeElimination.Displayed nextCover (sortEq := sortEq) next :=
  reCover firstCover nextCover first next same (compare firstCover nextCover first next same) display

theorem reCoverCanonical_section :
    composeMap (compare (sortEq := sortEq) firstCover nextCover first next same).forward
      (reCoverCanonical firstCover nextCover first next same display).sectionMap = display.sectionMap :=
  transport_section firstCover nextCover first next same (compare firstCover nextCover first next same) display


end DisplayedTransport

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.AdaptiveCoverRefinement
