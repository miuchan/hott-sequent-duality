import CubicalSignatureAdaptiveCoverRefinement
import CubicalSignatureAdaptiveCoverSeedChange

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.AdaptiveCoverSeedCoherence

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RawPrefixRecovery.Models (Rows Full)
open AdaptiveCoverRefinement (Completion)
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table} {body : Body (J := J) table}
  {I K : Type m} {priorParts : I → Prefix (C := C) header body} {laterParts : K → Prefix (C := C) header body}
  (prior : Cover header body priorParts) (later : Cover header body laterParts)
  {X Y : Diagram.{m,m,m} J}
  {smallPrior : MatchingRows (parts := priorParts) X} {smallLater : MatchingRows (parts := laterParts) X}
  {largePrior : MatchingRows (parts := priorParts) Y} {largeLater : MatchingRows (parts := laterParts) Y}

set_option hygiene false in
local notation "Written(" cover ")" => (stage (sortEq := sortEq) cover).written
set_option hygiene false in
local notation "Base(" cover "," seed ")" => free (sortEq := sortEq) cover seed
set_option hygiene false in
local notation "Records(" cover "," seed ")" => freeRows (sortEq := sortEq) cover seed
set_option hygiene false in
local notation "Unit(" cover "," seed ")" => unit (sortEq := sortEq) cover seed
set_option hygiene false in
local notation "CompletionAt(" cover "," seed ")" => Completion.form (Written(cover)) ((seed).glue (cover))

variable (smallAgrees : smallPrior.glue prior = smallLater.glue later)
  (largeAgrees : largePrior.glue prior = largeLater.glue later)
  (priorChange : AdaptiveCoverSeedChange.Change prior smallPrior largePrior)

private def copyAssigned {xs xs' : Rows (C := C) header.signature X} {ys ys' : Rows (C := C) header.signature Y}
    (first : xs = xs') (next : ys = ys') (input : RowImage.Strict xs ys) : RowImage.Strict xs' ys' := by
  cases first
  cases next
  exact input

private theorem copy_assigned_carrier {xs xs' : Rows (C := C) header.signature X} {ys ys' : Rows (C := C) header.signature Y}
    (first : xs = xs') (next : ys = ys') (input : RowImage.Strict xs ys) :
    (copyAssigned first next input).1 = input.1 := by
  cases first
  cases next
  rfl

/-- A cover comparison transports the original strict seed morphism,
including its actual constructor row function. -/
noncomputable def changeCover : AdaptiveCoverSeedChange.Change later smallLater largeLater :=
  copyAssigned smallAgrees largeAgrees priorChange

theorem change_cover_carrier :
    (changeCover prior later smallAgrees largeAgrees priorChange).1 = priorChange.1 :=
  copy_assigned_carrier smallAgrees largeAgrees priorChange

section Square

variable (laterChange : AdaptiveCoverSeedChange.Change later smallLater largeLater)
  (coincides : priorChange.1 = laterChange.1)
  (smallIso : Completion.Comparison (CompletionAt(prior,smallPrior)) (CompletionAt(later,smallLater)))
  (largeIso : Completion.Comparison (CompletionAt(prior,largePrior)) (CompletionAt(later,largeLater)))

include coincides

set_option hygiene false in
local notation "PriorMap" => AdaptiveCoverSeedChange.compare (sortEq := sortEq) prior priorChange
set_option hygiene false in
local notation "LaterMap" => AdaptiveCoverSeedChange.compare (sortEq := sortEq) later laterChange

/-- Either route sends a point in the old small free union to the same
point in the new large free union. Keeping only the common carrier
map of the seed arrow allows distinct duplicate-row witnesses. -/
theorem compare_square :
    composeMap (PriorMap).map largeIso.forward = composeMap smallIso.forward (LaterMap).map := by
  let across := composeMap smallIso.forward (LaterMap).map
  let route := composeMap across largeIso.backward
  have atSeed : composeMap (Unit(prior,smallPrior)) route = composeMap priorChange.1 (Unit(prior,largePrior)) := by
    have first : composeMap (Unit(prior,smallPrior)) route =
        composeMap (composeMap (Unit(later,smallLater)) (LaterMap).map) largeIso.backward :=
      congrArg (fun map => composeMap (composeMap map (LaterMap).map) largeIso.backward) smallIso.forwardUnit
    have second : composeMap (composeMap (Unit(later,smallLater)) (LaterMap).map) largeIso.backward =
        composeMap laterChange.1 (Unit(prior,largePrior)) :=
      (congrArg (fun map => composeMap map largeIso.backward) (LaterMap).onSeed).trans
        (congrArg (composeMap laterChange.1) largeIso.backwardUnit)
    exact first.trans (second.trans (congrArg (fun map => composeMap map (Unit(prior,largePrior))) coincides.symm))
  have same : route = (PriorMap).map :=
    AdaptiveCoverSeedChange.compare_unique prior priorChange
      ⟨route,composeRows (composeRows smallIso.forwardRows (LaterMap).rows) largeIso.backwardRows,atSeed⟩
  exact (congrArg (fun map => composeMap map largeIso.forward) same.symm).trans
    (congrArg (composeMap across) largeIso.rightInverse)

theorem compare_square_inverse :
    composeMap smallIso.backward (PriorMap).map = composeMap (LaterMap).map largeIso.backward := by
  have first := congrArg (composeMap smallIso.backward)
    (compare_square prior later priorChange laterChange coincides smallIso largeIso)
  have second : composeMap smallIso.backward (composeMap smallIso.forward (LaterMap).map) = (LaterMap).map :=
    congrArg (fun map => composeMap map (LaterMap).map) smallIso.rightInverse
  exact (congrArg (fun map => composeMap (composeMap smallIso.backward (PriorMap).map) map)
      largeIso.leftInverse.symm).trans
    (congrArg (fun map => composeMap map largeIso.backward) (first.trans second))

end Square

theorem canonical_square :
    composeMap (AdaptiveCoverSeedChange.compare (sortEq := sortEq) prior priorChange).map
      (AdaptiveCoverRefinement.compare (sortEq := sortEq) prior later largePrior largeLater largeAgrees).forward =
    composeMap (AdaptiveCoverRefinement.compare (sortEq := sortEq) prior later smallPrior smallLater smallAgrees).forward
      (AdaptiveCoverSeedChange.compare (sortEq := sortEq) later (changeCover prior later smallAgrees largeAgrees priorChange)).map :=
  compare_square prior later priorChange (changeCover prior later smallAgrees largeAgrees priorChange)
    (change_cover_carrier prior later smallAgrees largeAgrees priorChange).symm
    (AdaptiveCoverRefinement.compare prior later smallPrior smallLater smallAgrees)
    (AdaptiveCoverRefinement.compare prior later largePrior largeLater largeAgrees)


section Pullbacks

variable (laterChange : AdaptiveCoverSeedChange.Change later smallLater largeLater)
  (coincides : priorChange.1 = laterChange.1)
  (smallIso : Completion.Comparison (CompletionAt(prior,smallPrior)) (CompletionAt(later,smallLater)))
  (largeIso : Completion.Comparison (CompletionAt(prior,largePrior)) (CompletionAt(later,largeLater)))
  (display : AdaptiveCoverRelativeElimination.Displayed prior (sortEq := sortEq) largePrior)

set_option hygiene false in
local notation "PriorMap" => AdaptiveCoverSeedChange.compare (sortEq := sortEq) prior priorChange
set_option hygiene false in
local notation "LaterMap" => AdaptiveCoverSeedChange.compare (sortEq := sortEq) later laterChange
set_option hygiene false in
local notation "PriorPull" => AdaptiveCoverSeedChange.pulledDisplayed prior priorChange display
set_option hygiene false in
local notation "LaterDisplay" => AdaptiveCoverRefinement.reCover prior later largePrior largeLater largeAgrees largeIso display
set_option hygiene false in
local notation "First" => AdaptiveCoverRefinement.reCover prior later smallPrior smallLater smallAgrees smallIso (PriorPull)
set_option hygiene false in
local notation "Second" => AdaptiveCoverSeedChange.pulledDisplayed later laterChange (LaterDisplay)
set_option hygiene false in
local notation "PriorLeft" => DiagramPullback.left (PriorMap).map display.projection
set_option hygiene false in
local notation "PriorRight" => DiagramPullback.right (PriorMap).map display.projection
set_option hygiene false in
local notation "LaterLeft" => DiagramPullback.left (LaterMap).map (LaterDisplay).projection
set_option hygiene false in
local notation "LaterRight" => DiagramPullback.right (LaterMap).map (LaterDisplay).projection

include coincides in
private theorem forward_square :
    composeMap (composeMap (PriorLeft) smallIso.forward) (LaterMap).map =
      composeMap (PriorRight) (LaterDisplay).projection :=
  (congrArg (composeMap (PriorLeft))
    (compare_square prior later priorChange laterChange coincides smallIso largeIso).symm).trans
    (congrArg (fun map => composeMap map largeIso.forward)
      (DiagramPullback.commutes (PriorMap).map display.projection))

include coincides in
private theorem backward_square :
    composeMap (composeMap (LaterLeft) smallIso.backward) (PriorMap).map =
      composeMap (LaterRight) display.projection :=
  (congrArg (composeMap (LaterLeft))
    (compare_square_inverse prior later priorChange laterChange coincides smallIso largeIso)).trans
    ((congrArg (fun map => composeMap map largeIso.backward)
      (DiagramPullback.commutes (LaterMap).map (LaterDisplay).projection)).trans
      (congrArg (composeMap (composeMap (LaterRight) display.projection)) largeIso.leftInverse))

/-- The two routes between the same seed and cover move only the
small base coordinate of the actual paired total diagram. -/
noncomputable def commuteForward : DiagramMap (First).carrier (Second).carrier :=
  DiagramPullback.lift (LaterMap).map (LaterDisplay).projection
    (composeMap (PriorLeft) smallIso.forward) (PriorRight)
    (forward_square prior later largeAgrees priorChange laterChange coincides smallIso largeIso display)

noncomputable def commuteBackward : DiagramMap (Second).carrier (First).carrier :=
  DiagramPullback.lift (PriorMap).map display.projection
    (composeMap (LaterLeft) smallIso.backward) (LaterRight)
    (backward_square prior later largeAgrees priorChange laterChange coincides smallIso largeIso display)

set_option hygiene false in
local notation "Forward" =>
  commuteForward prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display
set_option hygiene false in
local notation "Backward" =>
  commuteBackward prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display

theorem forward_over :
    composeMap (Forward) (Second).projection = (First).projection :=
  DiagramMap.ext_components fun _ _ _ => rfl

theorem backward_over :
    composeMap (Backward) (First).projection = (Second).projection := by
  apply DiagramMap.ext_components
  intro i d point
  exact congrArg (fun map => (map.component i).apply point.val.1) smallIso.rightInverse

theorem forward_backward :
    composeMap (Forward) (Backward) = RowImage.identity (First).carrier := by
  apply DiagramMap.ext_components
  intro i d point
  exact Subtype.ext (Prod.ext (congrArg (fun map => (map.component i).apply point.val.1) smallIso.leftInverse) rfl)

theorem backward_forward :
    composeMap (Backward) (Forward) = RowImage.identity (Second).carrier := by
  apply DiagramMap.ext_components
  intro i d point
  exact Subtype.ext (Prod.ext (congrArg (fun map => (map.component i).apply point.val.1) smallIso.rightInverse) rfl)

private theorem sections_before_cover :
    composeMap (PriorPull).sectionMap (Forward) = composeMap smallIso.forward (Second).sectionMap := by
  have firstLeft := (PriorPull).section_projects
  have secondLeft := (Second).section_projects
  have firstRight := AdaptiveCoverSeedChange.pulled_section_reads_large prior priorChange display
  have secondRight := AdaptiveCoverSeedChange.pulled_section_reads_large later laterChange (LaterDisplay)
  have rightAgrees : composeMap (PriorPull).sectionMap (PriorRight) =
      composeMap smallIso.forward (composeMap (Second).sectionMap (LaterRight)) := by

    let before := (PriorMap).map
    let after := (LaterMap).map
    let oldSection := display.sectionMap
    let newSection := (LaterDisplay).sectionMap
    have across : composeMap largeIso.forward newSection = oldSection :=
      AdaptiveCoverRefinement.transport_section prior later largePrior largeLater largeAgrees largeIso display
    have first : composeMap before oldSection = composeMap (composeMap before largeIso.forward) newSection :=
      (congrArg (composeMap before) across).symm
    have second : composeMap (composeMap before largeIso.forward) newSection =
        composeMap smallIso.forward (composeMap after newSection) :=
      congrArg (fun map => composeMap map newSection)
        (compare_square prior later priorChange laterChange coincides smallIso largeIso)
    exact firstRight.trans (first.trans (second.trans (congrArg (composeMap smallIso.forward) secondRight.symm)))
  apply DiagramMap.ext_components
  intro i d point
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg ((smallIso.forward.component i).apply)
      (congrArg (fun map => (map.component i).apply point) firstLeft)).trans
      (congrArg (fun map => (map.component i).apply ((smallIso.forward.component i).apply point)) secondLeft).symm
  · exact congrArg (fun map => (map.component i).apply point) rightAgrees

/-- Refining first or changing the seed first selects exactly the
same section after transporting its genuine paired coordinates. -/
theorem section_commutes :
    composeMap (First).sectionMap (Forward) = (Second).sectionMap := by
  have start : composeMap smallIso.forward (First).sectionMap = (PriorPull).sectionMap :=
    AdaptiveCoverRefinement.transport_section prior later smallPrior smallLater smallAgrees smallIso (PriorPull)
  have forward : composeMap smallIso.forward (composeMap (First).sectionMap (Forward)) =
      composeMap smallIso.forward (Second).sectionMap :=
    (congrArg (fun map => composeMap map (Forward)) start).trans
      (sections_before_cover prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display)
  have removes (map : DiagramMap (Base(later,smallLater)) (Second).carrier) :
      composeMap smallIso.backward (composeMap smallIso.forward map) = map :=
    congrArg (fun base => composeMap base map) smallIso.rightInverse
  exact (removes _).symm.trans ((congrArg (composeMap smallIso.backward) forward).trans (removes _))

noncomputable def forwardFibre {i d} {point : ((Base(later,smallLater)).carrier i).At d}
    (value : SplitMotive.Fibre (First).projection point) :
    SplitMotive.Fibre (Second).projection point :=
  ⟨((Forward).component i).apply value.val,
    (congrArg (fun map => (map.component i).apply value.val)
      (forward_over prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display)).trans
      value.property⟩

noncomputable def backwardFibre {i d} {point : ((Base(later,smallLater)).carrier i).At d}
    (value : SplitMotive.Fibre (Second).projection point) :
    SplitMotive.Fibre (First).projection point :=
  ⟨((Backward).component i).apply value.val,
    (congrArg (fun map => (map.component i).apply value.val)
      (backward_over prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display)).trans
      value.property⟩

theorem fibre_commutes {i d} (point : ((Base(later,smallLater)).carrier i).At d) :
    forwardFibre prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display
      ((First).eliminate.value point) = (Second).eliminate.value point :=
  Subtype.ext (congrArg (fun map => (map.component i).apply point)
    (section_commutes prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display))

theorem forward_backward_fibre {i d} {point : ((Base(later,smallLater)).carrier i).At d}
    (value : SplitMotive.Fibre (First).projection point) :
    backwardFibre prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display
      (forwardFibre prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display value) = value :=
  Subtype.ext (congrArg (fun map => (map.component i).apply value.val)
    (forward_backward prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display))

theorem backward_forward_fibre {i d} {point : ((Base(later,smallLater)).carrier i).At d}
    (value : SplitMotive.Fibre (Second).projection point) :
    forwardFibre prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display
      (backwardFibre prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display value) = value :=
  Subtype.ext (congrArg (fun map => (map.component i).apply value.val)
    (backward_forward prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display))

set_option hygiene false in
local notation "OldRows" => AdaptiveCoverSeedChange.pulledRecords prior priorChange display
set_option hygiene false in
local notation "NewRows" => AdaptiveCoverSeedChange.pulledRecords later laterChange (LaterDisplay)
set_option hygiene false in
local notation "OldCommon" => (free_full (sortEq := sortEq) prior largePrior).1.functional
set_option hygiene false in
local notation "NewCommon" => (free_full (sortEq := sortEq) later largeLater).1.functional

private def identicalRows {Z : Diagram.{m,m,m} J} {a b : Rows (C := C) header.signature Z}
    (same : a = b) : DemandInterpretation.Map a b (RowImage.identity Z) := by
  cases same
  exact (RowImage.Strict.id a).2

private theorem identical_rows_inverse {Z : Diagram.{m,m,m} J} {a b : Rows (C := C) header.signature Z}
    (same : a = b) {op : header.signature.Operation} (row : a.Row op) :
    (identicalRows same.symm).row ((identicalRows same).row row) = row := by
  cases same
  rfl

private theorem total_agrees :
    (LaterDisplay).rows.glue later = display.rows.glue prior :=
  AdaptiveCoverRefinement.reCover_glued prior later largePrior largeLater largeAgrees largeIso display

/-- The forward comparison keeps the selected local total witness,
and applies only the small-cover comparison to the other witness. -/
noncomputable def forwardRows : DemandInterpretation.Map (OldRows) (NewRows) (Forward) :=
  DemandInterpretation.Pullback.liftRows (LaterMap).rows (LaterDisplay).gluedProjection (NewCommon)
    (composeRows (DemandInterpretation.Pullback.leftRows (PriorMap).rows display.gluedProjection (OldCommon))
      smallIso.forwardRows)
    (composeRows (DemandInterpretation.Pullback.rightRows (PriorMap).rows display.gluedProjection (OldCommon))
      (identicalRows (total_agrees prior later largeAgrees largeIso display).symm))
    (forward_square prior later largeAgrees priorChange laterChange coincides smallIso largeIso display)

noncomputable def backwardRows : DemandInterpretation.Map (NewRows) (OldRows) (Backward) :=
  DemandInterpretation.Pullback.liftRows (PriorMap).rows display.gluedProjection (OldCommon)
    (composeRows (DemandInterpretation.Pullback.leftRows (LaterMap).rows (LaterDisplay).gluedProjection (NewCommon))
      smallIso.backwardRows)
    (composeRows (DemandInterpretation.Pullback.rightRows (LaterMap).rows (LaterDisplay).gluedProjection (NewCommon))
      (identicalRows (total_agrees prior later largeAgrees largeIso display)))
    (backward_square prior later largeAgrees priorChange laterChange coincides smallIso largeIso display)

set_option hygiene false in
local notation "RowsForward" =>
  forwardRows prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display
set_option hygiene false in
local notation "RowsBackward" =>
  backwardRows prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display

private theorem pair_row_ext {F G T : Diagram.{m,m,m} J}
    {f : DiagramMap F T} {g : DiagramMap G T}
    {xs : Rows (C := C) header.signature F} {ys : Rows (C := C) header.signature G}
    {op : header.signature.Operation}
    {first next : DemandInterpretation.Pullback.Row (f := f) (g := g) (x := xs) (y := ys) op}
    (atLeft : first.left = next.left) (atRight : first.right = next.right) : first = next := by
  cases first
  cases next
  cases atLeft
  cases atRight
  rfl

theorem forward_backward_rows {op : header.signature.Operation} (row : (OldRows).Row op) :
    (RowsBackward).row ((RowsForward).row row) = row :=
  pair_row_ext
    (congrArg (fun map : RowImage.Strict (Records(prior,smallPrior)) (Records(prior,smallPrior)) =>
      map.2.row row.left) smallIso.leftRowsInverse)
    (identical_rows_inverse (total_agrees prior later largeAgrees largeIso display).symm row.right)

theorem backward_forward_rows {op : header.signature.Operation} (row : (NewRows).Row op) :
    (RowsForward).row ((RowsBackward).row row) = row :=
  pair_row_ext
    (congrArg (fun map : RowImage.Strict (Records(later,smallLater)) (Records(later,smallLater)) =>
      map.2.row row.left) smallIso.rightRowsInverse)
    (identical_rows_inverse (total_agrees prior later largeAgrees largeIso display) row.right)


/-- Evaluation itself is transported across the strict map on paired
witnesses, with an exact inverse on its changed environment. -/
theorem evaluation_commutes {scope : DemandScope.{m,m,m} J} (env : scope.Env (First).carrier)
    {i d} (term : DemandTerm (header.signature.profile C) scope i d)
    (value : ((First).carrier.carrier i).At d) :
    DemandTerm.Eval (OldRows) env term value ↔
      DemandTerm.Eval (NewRows) (env.map (Forward)) term (((Forward).component i).apply value) := by
  constructor
  · exact fun evaluated => evaluated.map (RowsForward)
  · intro evaluated
    have restores := forward_backward prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display
    have sameEnv : (env.map (Forward)).map (Backward) = env :=
      congrArg (fun map => env.map map) restores
    have sameValue : ((Backward).component i).apply (((Forward).component i).apply value) = value :=
      congrArg (fun map => (map.component i).apply value) restores
    exact sameValue ▸ (sameEnv ▸ evaluated.map (RowsBackward))

/-- The second route has the computation of the first route at the
transported paired row, for every actual indexed or higher law and
every simultaneous typed substitution. -/
theorem substituted_law_commutes {i d} (law : (Written(prior)).Law i d)
    (row : (Records(prior,smallPrior)).Row ((Written(prior)).equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (Base(prior,smallPrior)))
    (entries : Code.Substitution header.signature (header.signature.head ((Written(prior)).equation law).op).inputs.scope scope)
    (argumentsEvaluate : ∀ slot, DemandTerm.Eval (Records(prior,smallPrior)) env ((entries slot).lower C)
      ((Records(prior,smallPrior)).input row slot)) :
    let eq := (Written(prior)).equation law
    let chosen := (AdaptiveCoverSeedChange.pairedSectionRows prior priorChange display).row row
    DemandTerm.Eval (NewRows) ((env.map smallIso.forward).map (Second).sectionMap)
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe ((NewRows).output ((RowsForward).row chosen))) := by
  let eq := (Written(prior)).equation law
  let chosen := (AdaptiveCoverSeedChange.pairedSectionRows prior priorChange display).row row
  let paired := AdaptiveCoverSeedChange.pairedSection prior priorChange display
  have read := AdaptiveCoverSeedChange.paired_section_law prior priorChange display law row env entries argumentsEvaluate
  have moved := read.map (RowsForward)
  have environment : (env.map paired).map (Forward) = (env.map smallIso.forward).map (Second).sectionMap :=
    congrArg (fun map => env.map map)
      ((congrArg (fun map => composeMap map (Forward))
        (AdaptiveCoverSeedChange.pulled_section_is_pair prior priorChange display).symm).trans
        (sections_before_cover prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display))
  have observed :
      (eq.lower C).observe ((NewRows).output ((RowsForward).row chosen)) =
        ((Forward).component i).apply ((eq.lower C).observe ((OldRows).output chosen)) :=
    (congrArg (eq.lower C).observe ((RowsForward).output chosen)).trans
      ((eq.lower C).observe_map (Forward) ((OldRows).output chosen))
  change DemandTerm.Eval (NewRows) ((env.map smallIso.forward).map (Second).sectionMap)
    ((eq.result.substitute entries).lower C) ((eq.lower C).observe ((NewRows).output ((RowsForward).row chosen)))
  exact observed.symm ▸ (environment ▸ moved)

theorem derived_center_commutes :
    composeMap
      (AdaptiveCoverDerivedElimination.initialMap later smallLater
        (AdaptiveCoverDerivedElimination.displayedSeparated later smallLater (First))).val.carrier (Forward) =
    (AdaptiveCoverDerivedElimination.initialMap later smallLater
      (AdaptiveCoverDerivedElimination.displayedSeparated later smallLater (Second))).val.carrier :=
  (congrArg (fun map => composeMap map (Forward))
    (AdaptiveCoverDerivedElimination.center_is_local_elimination later smallLater (First))).trans
    ((section_commutes prior later smallAgrees largeAgrees priorChange laterChange coincides smallIso largeIso display).trans
      (AdaptiveCoverDerivedElimination.center_is_local_elimination later smallLater (Second)).symm)


end Pullbacks

section Pasting

private theorem copy_assigned_twice {a b c : Rows (C := C) header.signature X}
    {u v w : Rows (C := C) header.signature Y}
    (first : a = b) (second : b = c) (initial : u = v) (terminal : v = w)
    (input : RowImage.Strict a u) :
    copyAssigned second terminal (copyAssigned first initial input) =
      copyAssigned (first.trans second) (initial.trans terminal) input := by
  cases first
  cases second
  cases initial
  cases terminal
  rfl

private theorem copy_assigned_compose {Z : Diagram.{m,m,m} J}
    {a b : Rows (C := C) header.signature X} {u v : Rows (C := C) header.signature Y}
    {r s : Rows (C := C) header.signature Z}
    (first : a = b) (middle : u = v) (last : r = s)
    (input : RowImage.Strict a u) (next : RowImage.Strict u r) :
    copyAssigned first last (input.thenMap next) =
      (copyAssigned first middle input).thenMap (copyAssigned middle last next) := by
  cases first
  cases middle
  cases last
  rfl

variable {L : Type m} {finalParts : L → Prefix (C := C) header body}
  (finalCover : Cover header body finalParts)
  {smallFinal : MatchingRows (parts := finalParts) X} {largeFinal : MatchingRows (parts := finalParts) Y}
  (smallFinishes : smallLater.glue later = smallFinal.glue finalCover)
  (largeFinishes : largeLater.glue later = largeFinal.glue finalCover)

theorem change_cover_twice :
    changeCover later finalCover smallFinishes largeFinishes
      (changeCover prior later smallAgrees largeAgrees priorChange) =
    changeCover prior finalCover (smallAgrees.trans smallFinishes) (largeAgrees.trans largeFinishes) priorChange :=
  copy_assigned_twice smallAgrees smallFinishes largeAgrees largeFinishes priorChange

set_option hygiene false in
local notation "RefineSmallOne" => AdaptiveCoverRefinement.compare (sortEq := sortEq) prior later smallPrior smallLater smallAgrees
set_option hygiene false in
local notation "RefineSmallTwo" => AdaptiveCoverRefinement.compare (sortEq := sortEq) later finalCover smallLater smallFinal smallFinishes
set_option hygiene false in
local notation "RefineLargeOne" => AdaptiveCoverRefinement.compare (sortEq := sortEq) prior later largePrior largeLater largeAgrees
set_option hygiene false in
local notation "RefineLargeTwo" => AdaptiveCoverRefinement.compare (sortEq := sortEq) later finalCover largeLater largeFinal largeFinishes
set_option hygiene false in
local notation "PriorCompare" => AdaptiveCoverSeedChange.compare (sortEq := sortEq) prior priorChange
set_option hygiene false in
local notation "FinalCompare" => AdaptiveCoverSeedChange.compare (sortEq := sortEq) finalCover
  (changeCover prior finalCover (smallAgrees.trans smallFinishes) (largeAgrees.trans largeFinishes) priorChange)


private theorem paste_cubical
    {A B C₁ D E F : Diagram.{m,m,m} J}
    (before : DiagramMap A B) (after : DiagramMap E F)
    (smallOne : DiagramMap A C₁) (smallTwo : DiagramMap C₁ E)
    (largeOne : DiagramMap B D) (largeTwo : DiagramMap D F)
    (smallDirect : DiagramMap A E) (largeDirect : DiagramMap B F)
    (small : composeMap smallOne smallTwo = smallDirect)
    (large : composeMap largeOne largeTwo = largeDirect)
    (square : composeMap before largeDirect = composeMap smallDirect after) :
    composeMap (composeMap before largeOne) largeTwo = composeMap (composeMap smallOne smallTwo) after :=
  (congrArg (composeMap before) large).trans
    (square.trans (congrArg (fun map => composeMap map after) small.symm))

/-- Pasting two cover refinements gives the same square as performing
the single canonical change to the third cover. -/
theorem cover_pasting :
    composeMap (composeMap (PriorCompare).map (RefineLargeOne).forward) (RefineLargeTwo).forward =
    composeMap (composeMap (RefineSmallOne).forward (RefineSmallTwo).forward) (FinalCompare).map := by
  have largePaste := AdaptiveCoverRefinement.compare_coherent (sortEq := sortEq)
    prior later largePrior largeLater finalCover largeFinal largeAgrees largeFinishes
  have smallPaste := AdaptiveCoverRefinement.compare_coherent (sortEq := sortEq)
    prior later smallPrior smallLater finalCover smallFinal smallAgrees smallFinishes
  have direct := canonical_square (sortEq := sortEq) prior finalCover
    (smallAgrees.trans smallFinishes) (largeAgrees.trans largeFinishes) priorChange

  exact paste_cubical (PriorCompare).map (FinalCompare).map
    (RefineSmallOne).forward (RefineSmallTwo).forward (RefineLargeOne).forward (RefineLargeTwo).forward
    (AdaptiveCoverRefinement.compare (sortEq := sortEq) prior finalCover smallPrior smallFinal
      (smallAgrees.trans smallFinishes)).forward
    (AdaptiveCoverRefinement.compare (sortEq := sortEq) prior finalCover largePrior largeFinal
      (largeAgrees.trans largeFinishes)).forward smallPaste largePaste direct


variable {Z : Diagram.{m,m,m} J}
  {lastPrior : MatchingRows (parts := priorParts) Z} {lastLater : MatchingRows (parts := laterParts) Z}
  (lastAgrees : lastPrior.glue prior = lastLater.glue later)
  (next : AdaptiveCoverSeedChange.Change prior largePrior lastPrior)

/-- Composition of seed changes is preserved on their actual row
maps when passing to the other accepted cover. -/
theorem change_cover_compose :
    changeCover prior later smallAgrees lastAgrees (priorChange.thenMap next) =
      (changeCover prior later smallAgrees largeAgrees priorChange).thenMap
        (changeCover prior later largeAgrees lastAgrees next) :=
  copy_assigned_compose smallAgrees largeAgrees lastAgrees priorChange next

private theorem paste_cubical_seeds
    {A B C₁ D E F : Diagram.{m,m,m} J}
    (fromCover : DiagramMap A D) (toCover : DiagramMap C₁ F)
    (priorOne : DiagramMap A B) (priorTwo : DiagramMap B C₁)
    (laterOne : DiagramMap D E) (laterTwo : DiagramMap E F)
    (priorDirect : DiagramMap A C₁) (laterDirect : DiagramMap D F)
    (priorExact : priorDirect = composeMap priorOne priorTwo)
    (laterExact : laterDirect = composeMap laterOne laterTwo)
    (square : composeMap priorDirect toCover = composeMap fromCover laterDirect) :
    composeMap (composeMap priorOne priorTwo) toCover = composeMap fromCover (composeMap laterOne laterTwo) :=
  (congrArg (fun map => composeMap map toCover) priorExact.symm).trans
    (square.trans (congrArg (composeMap fromCover) laterExact))

set_option hygiene false in
local notation "FollowPrior" => AdaptiveCoverSeedChange.compare (sortEq := sortEq) prior next
set_option hygiene false in
local notation "LiftFirst" => changeCover prior later smallAgrees largeAgrees priorChange
set_option hygiene false in
local notation "LiftNext" => changeCover prior later largeAgrees lastAgrees next
set_option hygiene false in
local notation "LiftDirect" => changeCover prior later smallAgrees lastAgrees (priorChange.thenMap next)
set_option hygiene false in
local notation "InitialIso" =>
  AdaptiveCoverRefinement.compare (sortEq := sortEq) prior later smallPrior smallLater smallAgrees
set_option hygiene false in
local notation "TerminalIso" =>
  AdaptiveCoverRefinement.compare (sortEq := sortEq) prior later lastPrior lastLater lastAgrees

/-- Pasting two strict seed maps and then changing the cover satisfies
the same cubical comparison as changing their covers first. -/
theorem seed_pasting :
    composeMap (composeMap (PriorCompare).map (FollowPrior).map) (TerminalIso).forward =
    composeMap (InitialIso).forward
      (composeMap (AdaptiveCoverSeedChange.compare (sortEq := sortEq) later (LiftFirst)).map
        (AdaptiveCoverSeedChange.compare (sortEq := sortEq) later (LiftNext)).map) := by
  have before := AdaptiveCoverSeedChange.compare_compose (sortEq := sortEq) prior priorChange next
  have after := AdaptiveCoverSeedChange.compare_compose (sortEq := sortEq) later (LiftFirst) (LiftNext)
  have change :
      (AdaptiveCoverSeedChange.compare (sortEq := sortEq) later (LiftDirect)).map =
        (AdaptiveCoverSeedChange.compare (sortEq := sortEq) later ((LiftFirst).thenMap (LiftNext))).map :=
    congrArg (fun map : AdaptiveCoverSeedChange.Change later smallLater lastLater =>
      (AdaptiveCoverSeedChange.compare (sortEq := sortEq) later map).map)
      (change_cover_compose prior later smallAgrees largeAgrees priorChange lastAgrees next)
  have direct := canonical_square (sortEq := sortEq) prior later smallAgrees lastAgrees (priorChange.thenMap next)
  exact paste_cubical_seeds (InitialIso).forward (TerminalIso).forward
    (PriorCompare).map (FollowPrior).map
    (AdaptiveCoverSeedChange.compare (sortEq := sortEq) later (LiftFirst)).map
    (AdaptiveCoverSeedChange.compare (sortEq := sortEq) later (LiftNext)).map
    (AdaptiveCoverSeedChange.compare (sortEq := sortEq) prior (priorChange.thenMap next)).map
    (AdaptiveCoverSeedChange.compare (sortEq := sortEq) later (LiftDirect)).map
    before (change.trans after) direct


end Pasting


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.AdaptiveCoverSeedCoherence
