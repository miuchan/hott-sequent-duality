import CubicalSignatureAdaptiveCoverDerivedElimination
import CubicalSignatureConsequentPullbacks

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.AdaptiveCoverSeedChange

open Signature LedgerIteration ConstructorCharts ScheduledTarget PresentationEquivalence
open DeclarativeRaw.Named (Names)
open RawPrefixRecovery.Models (Rows Full)
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table} {body : Body (J := J) table}
  {I : Type m} {parts : I → Prefix (C := C) header body} (covers : Cover header body parts)
  {X Y Z : Diagram.{m,m,m} J} {small : MatchingRows (parts := parts) X} {large : MatchingRows (parts := parts) Y}

set_option hygiene false in
local notation "Limit" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Base(" seed ")" => free (sortEq := sortEq) covers seed
set_option hygiene false in
local notation "Records(" seed ")" => freeRows (sortEq := sortEq) covers seed
set_option hygiene false in
local notation "Unit(" seed ")" => unit (sortEq := sortEq) covers seed

/-- A morphism of the original assigned tables in the accepted cover. -/
abbrev Change (first : MatchingRows (parts := parts) X) (next : MatchingRows (parts := parts) Y) :=
  RowImage.Strict (first.glue covers) (next.glue covers)

/-- Compatible source tables permit a strict seed change precisely
when the underlying cubical map has a strict interpretation in each
of the independently checked pieces. -/
theorem change_iff_local (first : MatchingRows (parts := parts) X)
    (next : MatchingRows (parts := parts) Y) (map : DiagramMap X Y) :
    Nonempty (DemandInterpretation.Map (first.glue covers) (next.glue covers) map) ↔
      ∀ level, Nonempty (DemandInterpretation.Map (first.atPiece level) (next.atPiece level) map) := by
  rw [strict_iff covers]
  apply forall_congr'
  intro level
  simp only [LocalMap,first.restrict_glue covers level,next.restrict_glue covers level]

variable (change : Change covers small large)

/-- A strict comparison of the two actual free unions, extending the
chosen map of their original assigned rows on carriers. -/
structure Comparison where
  map : DiagramMap (Base(small)) (Base(large))
  rows : DemandInterpretation.Map (Records(small)) (Records(large)) map
  onSeed : composeMap (Unit(small)) map = composeMap change.1 (Unit(large))

private theorem universal :
    ∃ result : Comparison (sortEq := sortEq) covers change,
      ∀ other : Comparison (sortEq := sortEq) covers change, other.map = result.map := by
  obtain ⟨map,⟨rows⟩,agrees,unique⟩ := RelativeModel.initial (Limit) (small.glue covers)
    (stage (sortEq := sortEq) covers).certificate.typed (Records(large))
    (free_full covers large).1 (free_full covers large).2 (composeMap change.1 (Unit(large)))
    (composeRows change.2 (RelativeModel.unitRows (Limit) (large.glue covers)))
  exact ⟨⟨map,rows,agrees⟩,fun other => unique other.map other.rows other.onSeed⟩

noncomputable def compare : Comparison (sortEq := sortEq) covers change :=
  Classical.choose (universal covers change)

theorem compare_unique (other : Comparison (sortEq := sortEq) covers change) :
    other.map = (compare covers change).map :=
  Classical.choose_spec (universal covers change) other

theorem compare_identity (a : MatchingRows (parts := parts) X) :
    (compare (sortEq := sortEq) covers (RowImage.Strict.id (a.glue covers))).map = RowImage.identity (Base(a)) :=
  (compare_unique covers _ ⟨RowImage.identity (Base(a)),(RowImage.Strict.id (Records(a))).2,rfl⟩).symm

theorem compare_compose {last : MatchingRows (parts := parts) Z} (next : Change covers large last) :
    (compare (sortEq := sortEq) covers (change.thenMap next)).map =
      composeMap (compare (sortEq := sortEq) covers change).map (compare (sortEq := sortEq) covers next).map := by
  let firstComparison := compare (sortEq := sortEq) covers change
  let nextComparison := compare (sortEq := sortEq) covers next
  have over : composeMap (Unit(small)) (composeMap firstComparison.map nextComparison.map) =
      composeMap (change.thenMap next).1 (Unit(last)) :=
    (congrArg (fun map => composeMap map nextComparison.map) firstComparison.onSeed).trans
      (congrArg (composeMap change.1) nextComparison.onSeed)
  exact (compare_unique covers _
    ⟨_,composeRows firstComparison.rows nextComparison.rows,over⟩).symm


section Pullback

variable (display : AdaptiveCoverRelativeElimination.Displayed covers (sortEq := sortEq) large)

set_option hygiene false in
local notation "ComparisonMap" => (compare (sortEq := sortEq) covers change).map
set_option hygiene false in
local notation "ComparisonRows" => (compare (sortEq := sortEq) covers change).rows
set_option hygiene false in
local notation "Projection" => display.projection
set_option hygiene false in
local notation "CommonFunctional" => (free_full (sortEq := sortEq) covers large).1.functional

/-- The actual base change uses the paired cubical diagram and the
actual paired original row witnesses, retaining their input tuples. -/
noncomputable abbrev pulledCarrier := DiagramPullback.diagram (ComparisonMap) (Projection)

noncomputable def pulledRecords : Rows (C := C) header.signature (pulledCarrier covers change display) :=
  DemandInterpretation.Pullback.records (ComparisonRows) display.gluedProjection (CommonFunctional)

theorem pulled_full : Full (Limit) (pulledRecords covers change display) :=
  ⟨DemandInterpretation.Pullback.full (ComparisonRows) display.gluedProjection (CommonFunctional)
      (free_full covers small).1 display.glued_full.1,
    ConsequentLaws.pullback_computes (Limit) (ComparisonRows) display.gluedProjection (CommonFunctional)
      (free_full covers small).2 display.glued_full.2⟩

private theorem seed_square :
    composeMap (Unit(small)) (ComparisonMap) =
      composeMap (composeMap change.1 display.originalLift) (Projection) :=
  (compare covers change).onSeed.trans (congrArg (composeMap change.1) display.overOriginal.symm)

noncomputable def pulledSeed : DiagramMap X (pulledCarrier covers change display) :=
  DiagramPullback.lift (ComparisonMap) (Projection) (Unit(small))
    (composeMap change.1 display.originalLift) (seed_square covers change display)

noncomputable def pulledSeedRows :
    DemandInterpretation.Map (small.glue covers) (pulledRecords covers change display) (pulledSeed covers change display) :=
  DemandInterpretation.Pullback.liftRows (ComparisonRows) display.gluedProjection (CommonFunctional)
    (RelativeModel.unitRows (Limit) (small.glue covers))
    (composeRows change.2 (AdaptiveCoverDerivedElimination.displayedFull covers large display).unit.2)
    (seed_square covers change display)

/-- The changed seed has an actual displayed algebra over the same
accepted prefix cover. Its local row tables are literal restrictions
of the strict paired global rows. -/
noncomputable def pulledDisplayed : AdaptiveCoverRelativeElimination.Displayed (sortEq := sortEq) covers small where
  carrier := pulledCarrier covers change display
  rows := MatchingRows.restrict (pulledRecords covers change display)
  full := (full_iff covers (pulledRecords covers change display)).mp (pulled_full covers change display)
  projection := DiagramPullback.left (ComparisonMap) (Projection)
  projectionRows level := restrictMap (parts := parts) level
    (DemandInterpretation.Pullback.leftRows (ComparisonRows) display.gluedProjection (CommonFunctional))
  originalLift := pulledSeed covers change display
  originalLiftRows level := by
    have strict := restrictMap (parts := parts) level (pulledSeedRows covers change display)
    exact (small.restrict_glue covers level) ▸ strict
  overOriginal := DiagramMap.ext_components fun _ _ _ => rfl

set_option hygiene false in
local notation "SmallDisplay" => pulledDisplayed covers change display

private theorem section_square :
    composeMap (RowImage.identity (Base(small))) (ComparisonMap) =
      composeMap (composeMap (ComparisonMap) display.sectionMap) (Projection) :=
  (congrArg (composeMap (ComparisonMap)) display.section_projects).symm

/-- The smaller section pairs the original small point with the
large eliminator evaluated at its comparison point. -/
noncomputable def pairedSection : DiagramMap (Base(small)) (pulledCarrier covers change display) :=
  DiagramPullback.lift (ComparisonMap) (Projection) (RowImage.identity (Base(small)))
    (composeMap (ComparisonMap) display.sectionMap) (section_square covers change display)

noncomputable def pairedSectionRows :
    DemandInterpretation.Map (Records(small)) (pulledRecords covers change display) (pairedSection covers change display) :=
  DemandInterpretation.Pullback.liftRows (ComparisonRows) display.gluedProjection (CommonFunctional)
    (RowImage.Strict.id (Records(small))).2 (composeRows (ComparisonRows) display.gluedSection)
    (section_square covers change display)

theorem paired_section_seed :
    composeMap (Unit(small)) (pairedSection covers change display) = pulledSeed covers change display := by
  apply DiagramMap.ext_components
  intro sort dim point
  apply Subtype.ext
  apply Prod.ext
  · rfl
  have compareAt := congrArg (fun map => (map.component sort).apply point) (compare (sortEq := sortEq) covers change).onSeed
  have liftAt := congrArg (fun map => (map.component sort).apply ((change.1.component sort).apply point)) display.section_seed
  exact (congrArg (display.sectionMap.component sort).apply compareAt).trans liftAt

theorem pulled_section_is_pair :
    (SmallDisplay).sectionMap = pairedSection covers change display :=
  ((SmallDisplay).section_unique _ (fun level => ⟨restrictMap (parts := parts) level (pairedSectionRows covers change display)⟩)
    (paired_section_seed covers change display)).symm

theorem pulled_section_reads_large :
    composeMap (SmallDisplay).sectionMap (DiagramPullback.right (ComparisonMap) (Projection)) =
      composeMap (ComparisonMap) display.sectionMap := by
  rw [pulled_section_is_pair covers change display]
  exact DiagramMap.ext_components fun _ _ _ => rfl

/-- Exact dependent fibre computation, evaluated at every original
sort and cube, including higher cubes and their signed restrictions. -/
theorem pulled_fibre_value {i d} (point : ((Base(small)).carrier i).At d) :
    ((SmallDisplay).eliminate.value point).val.val.2 =
      (display.eliminate.value (((ComparisonMap).component i).apply point)).val :=
  congrArg (fun map => (map.component i).apply point) (pulled_section_reads_large covers change display)

/-- Read the large fibre from the actual pullback fibre. The equation
is the one stored in the paired carrier composed with the small
fibre's stored projection. -/
def toLargeFibre {i d} {point : ((Base(small)).carrier i).At d}
    (value : SplitMotive.Fibre (SmallDisplay).projection point) :
    SplitMotive.Fibre (Projection) (((ComparisonMap).component i).apply point) :=
  ⟨value.val.val.2,value.val.property.trans (congrArg ((ComparisonMap).component i).apply value.property)⟩

def fromLargeFibre {i d} {point : ((Base(small)).carrier i).At d}
    (value : SplitMotive.Fibre (Projection) (((ComparisonMap).component i).apply point)) :
    SplitMotive.Fibre (SmallDisplay).projection point :=
  ⟨⟨(point,value.val),value.property⟩,rfl⟩

theorem large_small_fibre {i d} {point : ((Base(small)).carrier i).At d}
    (value : SplitMotive.Fibre (SmallDisplay).projection point) :
    fromLargeFibre covers change display (toLargeFibre covers change display value) = value :=
  Subtype.ext (Subtype.ext (Prod.ext value.property.symm rfl))

theorem small_large_fibre {i d} {point : ((Base(small)).carrier i).At d}
    (value : SplitMotive.Fibre (Projection) (((ComparisonMap).component i).apply point)) :
    toLargeFibre covers change display (fromLargeFibre covers change display value) = value :=
  Subtype.ext rfl

private theorem fibre_heq {i d} {first next : ((Base(large)).carrier i).At d}
    (same : first = next) {one : SplitMotive.Fibre (Projection) first}
    {two : SplitMotive.Fibre (Projection) next} (equalValue : one.val = two.val) : HEq one two := by
  cases same
  exact heq_of_eq (Subtype.ext equalValue)

theorem to_large_fibre_restrict {i d e} {point : ((Base(small)).carrier i).At d}
    (value : SplitMotive.Fibre (SmallDisplay).projection point) (sub : CubeSub d e) :
    HEq (toLargeFibre covers change display
      ((SplitMotive.ofMap (SmallDisplay).projection).family i |>.restrict value sub))
      ((SplitMotive.ofMap (Projection)).family i |>.restrict (toLargeFibre covers change display value) sub) :=
  fibre_heq covers display (((ComparisonMap).component i).natural point sub).symm rfl

theorem to_large_fibre_project {i k d} (arrow : J.Hom i k) {point : ((Base(small)).carrier i).At d}
    (value : SplitMotive.Fibre (SmallDisplay).projection point) :
    HEq (toLargeFibre covers change display ((SplitMotive.ofMap (SmallDisplay).projection).lift arrow value))
      ((SplitMotive.ofMap (Projection)).lift arrow (toLargeFibre covers change display value)) :=
  fibre_heq covers display ((ComparisonMap).commutes arrow point).symm rfl

theorem pulled_reads_dependent_value {i d} (point : ((Base(small)).carrier i).At d) :
    toLargeFibre covers change display ((SmallDisplay).eliminate.value point) =
      display.eliminate.value (((ComparisonMap).component i).apply point) :=
  Subtype.ext (pulled_fibre_value covers change display point)

set_option hygiene false in
local notation "Part(" level ")" => ((parts level).stage sortEq).written


set_option hygiene false in
local notation "LocalRecords(" seed "," level ")" => restrictRows (parts := parts) level (Records(seed))

noncomputable def localPairedRecords (level : I) :
    Rows (C := C) (localSignature (parts := parts) level) (pulledCarrier covers change display) :=
  DemandInterpretation.Pullback.records (restrictMap (parts := parts) level (ComparisonRows))
    (display.projectionRows level) ((full_iff covers (Records(large))).mp (free_full covers large) level).1.functional

/-- A local table and the globally paired table have inverse strict
identity-carrier maps. The forward and backward maps retain both
literal witnesses and every input and output after operation
relabelling. -/
structure PairedTableIso (level : I)
    (next : Rows (C := C) (localSignature (parts := parts) level) (pulledCarrier covers change display)) where
  forward : DemandInterpretation.Map ((SmallDisplay).rows.atPiece level) next (RowImage.identity _)
  backward : DemandInterpretation.Map next ((SmallDisplay).rows.atPiece level) (RowImage.identity _)
  forward_backward : ∀ {op} (entry : ((SmallDisplay).rows.atPiece level).Row op), backward.row (forward.row entry) = entry
  backward_forward : ∀ {op} (entry : next.Row op), forward.row (backward.row entry) = entry

private noncomputable def pulled_restriction_of (level : I)
    {targetRows : Rows (C := C) (localSignature (parts := parts) level) display.carrier}
    (same : restrictRows (parts := parts) level (display.rows.glue covers) = targetRows)
    (projectionRows : DemandInterpretation.Map targetRows (LocalRecords(large,level)) (Projection)) :
    PairedTableIso covers change display level
      (DemandInterpretation.Pullback.records (restrictMap (parts := parts) level (ComparisonRows)) projectionRows
        ((full_iff covers (Records(large))).mp (free_full covers large) level).1.functional) := by
  cases same
  exact ⟨⟨fun row => ⟨row.left,row.right,row.agrees⟩,fun _ _ => rfl,fun _ => rfl⟩,
    ⟨fun row => ⟨row.left,row.right,row.agrees⟩,fun _ _ => rfl,fun _ => rfl⟩,
    fun _ => rfl,fun _ => rfl⟩

/-- At every accepted piece the restriction of the new model reads
exactly the original two local witness functions. -/
noncomputable def pulledLocalIso (level : I) :
    PairedTableIso covers change display level (localPairedRecords covers change display level) :=
  pulled_restriction_of covers change display level (display.rows.restrict_glue covers level) (display.projectionRows level)

noncomputable def localSectionRows (level : I) :
    DemandInterpretation.Map (LocalRecords(small,level)) (localPairedRecords covers change display level)
      (pairedSection covers change display) :=
  composeRows (restrictMap (parts := parts) level (pairedSectionRows covers change display))
    (pulledLocalIso covers change display level).forward

/-- On an independently compiled prefix, the paired section computes
its original written law at the paired output after replacing the
entire typed slot family. -/
theorem paired_local_law (level : I) {i d} (law : (Part(level)).Law i d)
    (row : (LocalRecords(small,level)).Row ((Part(level)).equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (Base(small)))
    (entries : Code.Substitution (localSignature (parts := parts) level)
      ((localSignature (parts := parts) level).head ((Part(level)).equation law).op).inputs.scope scope)
    (argumentsEvaluate : ∀ slot, DemandTerm.Eval (LocalRecords(small,level)) env ((entries slot).lower C)
      ((LocalRecords(small,level)).input row slot)) :
    let eq := (Part(level)).equation law
    let pairedRows := localSectionRows covers change display level
    let records := localPairedRecords covers change display level
    DemandTerm.Eval records (env.map (pairedSection covers change display))
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe (records.output (pairedRows.row row))) := by
  let rows := localSectionRows covers change display level
  have smallFull : Full (Part(level)) (LocalRecords(small,level)) :=
    (full_iff covers (Records(small))).mp (free_full covers small) level
  exact ConsequentLaws.pullback_law_substitute (Part(level))
    (restrictMap (parts := parts) level (ComparisonRows)) (display.projectionRows level)
    ((full_iff covers (Records(large))).mp (free_full covers large) level).1.functional
    smallFull.1 (display.full level).1 smallFull.2 (display.full level).2 law (rows.row row)
    (env.map (pairedSection covers change display)) entries
    (fun slot => (rows.input row slot).symm ▸ (argumentsEvaluate slot).map rows)

/-- The checked global law, after arbitrary simultaneous typed
substitution, computes at the original pair of output witnesses. -/
theorem paired_section_law {i d} (law : (Limit).Law i d)
    (row : (Records(small)).Row ((Limit).equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (Base(small)))
    (entries : Code.Substitution header.signature (header.signature.head ((Limit).equation law).op).inputs.scope scope)
    (argumentsEvaluate : ∀ slot, DemandTerm.Eval (Records(small)) env ((entries slot).lower C)
      ((Records(small)).input row slot)) :
    let eq := (Limit).equation law
    let pairedRows := pairedSectionRows covers change display
    let records := pulledRecords covers change display
    DemandTerm.Eval records (env.map (pairedSection covers change display))
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe (records.output (pairedRows.row row))) := by
  let rows := pairedSectionRows covers change display
  exact ConsequentLaws.pullback_law_substitute (Limit) (ComparisonRows) display.gluedProjection (CommonFunctional)
    (free_full covers small).1 display.glued_full.1 (free_full covers small).2 display.glued_full.2
    law (rows.row row) (env.map (pairedSection covers change display)) entries
    (fun slot => (rows.input row slot).symm ▸ (argumentsEvaluate slot).map rows)


/-- The centre chosen by the derived section comparison changes along
the same strict map as the ordinary dependent eliminator. -/
theorem pulled_derived_center_reads_large :
    composeMap (AdaptiveCoverDerivedElimination.initialMap covers small
      (AdaptiveCoverDerivedElimination.displayedSeparated covers small (SmallDisplay))).val.carrier
      (DiagramPullback.right (ComparisonMap) (Projection)) =
    composeMap (ComparisonMap) (AdaptiveCoverDerivedElimination.initialMap covers large
      (AdaptiveCoverDerivedElimination.displayedSeparated covers large display)).val.carrier := by
  rw [AdaptiveCoverDerivedElimination.center_is_local_elimination,
    AdaptiveCoverDerivedElimination.center_is_local_elimination]
  exact pulled_section_reads_large covers change display


end Pullback

section IteratedChange

variable {last : MatchingRows (parts := parts) Z} (next : Change covers large last)
  (display : AdaptiveCoverRelativeElimination.Displayed covers (sortEq := sortEq) last)

set_option hygiene false in
local notation "MiddleDisplay" => pulledDisplayed covers next display
set_option hygiene false in
local notation "Iterated" => pulledDisplayed covers change (MiddleDisplay)
set_option hygiene false in
local notation "Direct" => pulledDisplayed covers (change.thenMap next) display

/-- Two successive pullbacks and one pullback along the composed
seed map give the same actual dependent value in the final fibre.
The heterogeneous equality uses the canonical strict comparison
of the two base points. -/
theorem iterated_elimination_value {i d} (point : ((Base(small)).carrier i).At d) :
    HEq (toLargeFibre covers next display
      (toLargeFibre covers change (MiddleDisplay) ((Iterated).eliminate.value point)))
      (toLargeFibre covers (change.thenMap next) display ((Direct).eliminate.value point)) := by
  let through := ((compare (sortEq := sortEq) covers change).map.component i).apply point
  let staged := ((compare (sortEq := sortEq) covers next).map.component i).apply through
  let direct := ((compare (sortEq := sortEq) covers (change.thenMap next)).map.component i).apply point
  have same : staged = direct :=
    congrArg (fun map => (map.component i).apply point) (compare_compose (sortEq := sortEq) covers change next).symm
  have stagedReads :
      toLargeFibre covers next display (toLargeFibre covers change (MiddleDisplay) ((Iterated).eliminate.value point)) =
        display.eliminate.value staged :=
    (congrArg (toLargeFibre covers next display) (pulled_reads_dependent_value covers change (MiddleDisplay) point)).trans
      (pulled_reads_dependent_value covers next display through)
  have directReads :
      toLargeFibre covers (change.thenMap next) display ((Direct).eliminate.value point) =
        display.eliminate.value direct :=
    pulled_reads_dependent_value covers (change.thenMap next) display point
  exact fibre_heq covers display same
    ((congrArg Subtype.val stagedReads).trans
      ((congrArg (fun position => (display.eliminate.value position).val) same).trans
        (congrArg Subtype.val directReads).symm))

end IteratedChange


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.AdaptiveCoverSeedChange
