import CubicalSignatureNativePrefixDirectedRecursiveCells
import CubicalSignatureNativePrefixDirectedLimits
import CubicalPrincipalMatchingOrdinalRecursion

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower.Directed
open PrincipalMatching (DirectedStages OrdinalShape PriorHistories PriorCoherent CoherentExtension)

universe u

noncomputable section

variable {A : Context.{u}} {theory : Signature A}

section Flow

variable {I J : DirectedStages.{u}}

/-- The transition data are separated from the stage labels so that
    compatible earlier cuts can be read in one common labelling. -/
structure Flow (I : DirectedStages.{u}) (stage : I.Stage → Stage theory) where
  advance : ∀ {a b}, I.reaches a b → StageArrow (stage a) (stage b)
  identity : ∀ a, advance (I.refl a) = StageArrow.id (stage a)
  compose : ∀ {a b c} (f : I.reaches a b) (g : I.reaches b c),
    (advance f).thenDo (advance g) = advance (I.trans f g)

def History.toFlow (past : History theory I) : Flow I past.stages :=
  ⟨past.advance, past.advance_id, past.advance_comp⟩

namespace Flow

variable {stage : I.Stage → Stage theory} (flow : Flow I stage)

def history : History theory I := ⟨stage, flow.advance, flow.identity, flow.compose⟩

def reindex (label : J.Stage → I.Stage)
    (monotone : ∀ {a b}, J.reaches a b → I.reaches (label a) (label b)) :
    Flow J (fun point => stage (label point)) where
  advance proof := flow.advance (monotone proof)
  identity a := flow.identity (label a)
  compose f g := flow.compose (monotone f) (monotone g)

def changeStages {other : I.Stage → Stage theory} (equal : stage = other) : Flow I other :=
  equal ▸ flow

theorem ext {first next : Flow I stage}
    (same : ∀ {a b} (step : I.reaches a b), first.advance step = next.advance step) : first = next := by
  cases first
  cases next
  have equal := funext fun a => funext fun b => funext fun step => @same a b step
  cases equal
  rfl

theorem changeStages_reindex {other : I.Stage → Stage theory} (equal : stage = other)
    (label : J.Stage → I.Stage) (monotone : ∀ {a b}, J.reaches a b → I.reaches (label a) (label b)) :
    (flow.changeStages equal).reindex label monotone =
      (flow.reindex label monotone).changeStages (congrArg (fun values point => values (label point)) equal) := by
  cases equal
  rfl

end Flow

namespace Top

variable (past : History theory I)

private def stage : Option I.Stage → Stage theory
  | .some old => past.stages old
  | .none => past.attach

private def advance : ∀ {a b : I.withTop.Stage}, I.withTop.reaches a b →
    StageArrow (stage past a) (stage past b)
  | .some _, .some _, step => past.advance step
  | .some a, .none, _ => past.includeStage a
  | .none, .none, _ => StageArrow.id _
  | .none, .some _, impossible => impossible.elim

def attach : History theory I.withTop where
  stages := stage past
  advance := advance past
  advance_id a := by
    cases a with
    | none => rfl
    | some a => exact past.advance_id a
  advance_comp {a b c} f g := by
    cases a <;> cases b <;> cases c
    · exact StageArrow.ext rfl rfl
    · exact g.elim
    · exact f.elim
    · exact f.elim
    · exact StageArrow.ext rfl rfl
    · exact g.elim
    · exact past.include_commutes f
    · exact past.advance_comp f g

end Top
end Flow

section Order

variable (O : OrdinalShape.{u})

private def upperPoint (cut : O.Index) : O.Closed cut := ⟨cut, O.before_refl cut⟩

def closed (cut : O.Index) : DirectedStages.{u} where
  Stage := O.Closed cut
  reaches first next := O.atOrBefore first.val next.val
  start := upperPoint O cut
  refl a := O.before_refl a.val
  trans := O.before_trans
  upper a b := ⟨upperPoint O cut, a.property, b.property⟩

structure Window (O : OrdinalShape.{u}) (cut : O.Index) (theory : Signature A) where
  stages : O.Closed cut → Stage theory
  flow : Flow (closed O cut) stages

variable {O}

def Window.trim {lower higher : O.Index} (step : O.before lower higher)
    (large : Window O higher theory) : Window O lower theory where
  stages point := large.stages (O.closedInclusion (.inr step) point)
  flow := large.flow.reindex (J := closed O lower) (O.closedInclusion (.inr step)) (fun proof => proof)

namespace Windows

variable {cut : O.Index}
  (past : PriorHistories (Window O · theory) cut)
  (law : PriorCoherent (fun step (window : Window O _ theory) => window.trim step) past)

private abbrev Earlier := {point : O.Index // O.before point cut}

private abbrev earlierStage (a : Earlier (O := O) (cut := cut)) :=
  (past a.val a.property).stages (upperPoint O a.val)

include law in
private theorem namedStages (a : Earlier (O := O) (cut := cut)) :
    (past a.val a.property).stages = fun point => earlierStage past (OrdinalShape.earlierLabel a.property point) := by
  funext point
  rcases point with ⟨earlier, same | before⟩
  · subst earlier
    rfl
  · have exactWindow := law (O.trans before a.property) a.property before
    exact congrArg (fun w : Window O earlier theory => w.stages (upperPoint O earlier)) exactWindow

private def namedFlow (a : Earlier (O := O) (cut := cut)) :
    Flow (closed O a.val) (fun point => earlierStage past (OrdinalShape.earlierLabel a.property point)) :=
  (past a.val a.property).flow.changeStages (namedStages past law a)

private theorem normalize_trim {a b : O.Index} (step : O.before a b)
    {small : Window O a theory} {large : Window O b theory} (same : large.trim step = small)
    {named : O.Closed b → Stage theory}
    (nameLarge : large.stages = named)
    (nameSmall : small.stages = fun point => named (O.closedInclusion (.inr step) point)) :
    (large.flow.changeStages nameLarge).reindex (J := closed O a)
      (O.closedInclusion (.inr step)) (fun map => map) = small.flow.changeStages nameSmall := by
  subst small
  exact Flow.changeStages_reindex large.flow nameLarge (O.closedInclusion (.inr step) : O.Closed a → O.Closed b)
    (J := closed O a) (fun map => map)

private theorem named_trim {a b : Earlier (O := O) (cut := cut)} (step : O.before a.val b.val) :
    (namedFlow past law b).reindex (J := closed O a.val) (O.closedInclusion (.inr step)) (fun proof => proof) =
      namedFlow past law a :=
  normalize_trim step (law a.property b.property step) (namedStages past law b) (namedStages past law a)

private def earlierAdvance {a b : Earlier (O := O) (cut := cut)} (step : O.atOrBefore a.val b.val) :
    StageArrow (earlierStage past a) (earlierStage past b) :=
  (namedFlow past law b).advance (a := ⟨a.val, step⟩) (b := upperPoint O b.val) step

private theorem earlier_agrees {a b c : Earlier (O := O) (cut := cut)}
    (step : O.atOrBefore a.val b.val) (next : O.atOrBefore b.val c.val) :
    earlierAdvance past law step =
      (namedFlow past law c).advance (a := ⟨a.val, O.before_trans step next⟩) (b := ⟨b.val, next⟩) step := by
  rcases next with eq | next
  · have same : b = c := Subtype.ext eq
    subst c
    rfl
  · exact (congrArg (fun flow => flow.advance (a := ⟨a.val, step⟩) (b := upperPoint O b.val) step)
      (named_trim past law next)).symm

def earlierHistory (start : Earlier (O := O) (cut := cut)) : History theory (O.predecessors cut start) where
  stages := earlierStage past
  advance step := earlierAdvance past law step
  advance_id a := (namedFlow past law a).identity (upperPoint O a.val)
  advance_comp {a b c} first next :=
    (congrArg (fun map => map.thenDo (earlierAdvance past law next)) (earlier_agrees past law first next)).trans
      ((namedFlow past law c).compose (a := ⟨a.val, O.before_trans first next⟩) (b := ⟨b.val, next⟩)
        (c := upperPoint O c.val) first next)

private def present {I : DirectedStages.{u}} (history : History theory I)
    (label : O.Closed cut → I.Stage)
    (monotone : ∀ {a b}, O.atOrBefore a.val b.val → I.reaches (label a) (label b)) : Window O cut theory where
  stages point := history.stages (label point)
  flow := (History.toFlow history).reindex (J := closed O cut) label monotone

private theorem present_congr {I : DirectedStages.{u}} (history : History theory I)
    {label other : O.Closed cut → I.Stage} (same : label = other)
    (first : ∀ {a b}, O.atOrBefore a.val b.val → I.reaches (label a) (label b))
    (next : ∀ {a b}, O.atOrBefore a.val b.val → I.reaches (other a) (other b)) :
    present history label first = present history other next := by
  cases same
  rfl

private theorem window_reads {j : O.Index} (window : Window O j theory)
    {stages : O.Closed j → Stage theory} (named : window.stages = stages) :
    Window.mk stages (window.flow.changeStages named) = window := by
  cases named
  cases window
  rfl

private theorem present_earlier (start : Earlier (O := O) (cut := cut))
    (a : Earlier (O := O) (cut := cut)) :
    present (earlierHistory past law start) (OrdinalShape.earlierLabel a.property) (fun proof => proof) =
      past a.val a.property := by
  have comparison : (History.toFlow (earlierHistory past law start)).reindex (J := closed O a.val)
      (OrdinalShape.earlierLabel a.property) (fun proof => proof) = namedFlow past law a := by
    apply Flow.ext
    intro left right step
    exact earlier_agrees past law (a := OrdinalShape.earlierLabel a.property left)
      (b := OrdinalShape.earlierLabel a.property right) (c := a) step right.property
  exact (congrArg (fun flow => Window.mk _ flow) comparison).trans
    (window_reads (past a.val a.property) (namedStages past law a))

private def attachEarlier (start : Earlier (O := O) (cut := cut)) : Window O cut theory :=
  present (Top.attach (earlierHistory past law start)) (O.closedToTop cut) (O.closedToTop_monotone cut start)

private theorem attachEarlier_trim (start : Earlier (O := O) (cut := cut)) {a : O.Index} (less : O.before a cut) :
    (attachEarlier past law start).trim less = past a less := by
  have labels : (fun point : O.Closed a => O.closedToTop cut (O.closedInclusion (.inr less) point)) =
      (fun point => some (OrdinalShape.earlierLabel less point)) :=
    funext fun point => O.closedToTop_strict cut (O.closedInclusion (.inr less) point)
      ((OrdinalShape.earlierLabel less point).property)
  have named := present_congr (Top.attach (earlierHistory past law start)) labels
    (fun proof => O.closedToTop_monotone cut start proof) (fun (proof : O.atOrBefore _ _) => proof)
  exact named.trans (present_earlier past law start ⟨a, less⟩)

/-- Every strict predecessor chart is preserved, including its whole
    operations. This is an actual new cut, with no continuity assumption. -/
def extendWindow (base : Stage theory) : Window O cut theory := by
  classical
  exact if available : Nonempty (Earlier (O := O) (cut := cut)) then
    attachEarlier past law (Classical.choice available)
  else {
    stages := fun _ => base
    flow := ⟨fun _ => StageArrow.id _, fun _ => rfl, fun _ _ => StageArrow.ext rfl rfl⟩ }

theorem extendWindow_trim (base : Stage theory) {a : O.Index} (less : O.before a cut) :
    (extendWindow past law base).trim less = past a less := by
  classical
  have available : Nonempty (Earlier (O := O) (cut := cut)) := ⟨⟨a, less⟩⟩
  unfold extendWindow
  rw [dite_eq_left available]
  exact attachEarlier_trim past law (Classical.choice available) less

end Windows

namespace FromStage

variable (O) (theory) (base : Stage theory)

/-- Well-founded assembly on the original ordinal-shaped order. The
    coherence of predecessor windows is derived by the certified recursion. -/
def assembly : CoherentExtension (O := O) (Window O · theory) where
  trim step window := window.trim step
  extend _ past coherent := Windows.extendWindow past coherent base
  preserves _ past coherent {_} step := Windows.extendWindow_trim past coherent base step

def atCut (cut : O.Index) : Window O cut theory :=
  ((assembly (O := O) theory base).build cut).val

theorem windows_agree {a b : O.Index} (less : O.before a b) :
    (atCut (O := O) theory base b).trim less = atCut (O := O) theory base a :=
  (assembly (O := O) theory base).build_trim less

def stage (cut : O.Index) : Stage theory := (atCut (O := O) theory base cut).stages (upperPoint O cut)


theorem stage_at_label {cut : O.Index} (point : O.Closed cut) :
    (atCut (O := O) (theory := theory) (base := base) cut).stages point = stage (O := O) (theory := theory) (base := base) point.val := by
  rcases point with ⟨a, same | less⟩
  · subst a
    rfl
  · exact congrArg (fun window : Window O a theory => window.stages (upperPoint O a))
      (windows_agree (O := O) (theory := theory) (base := base) less)

private def certifiedFlow (cut : O.Index) : Flow (closed O cut) (fun point => stage (O := O) (theory := theory) (base := base) point.val) :=
  (atCut (O := O) (theory := theory) (base := base) cut).flow.changeStages (funext (fun point => stage_at_label (O := O) (theory := theory) (base := base) point))

private theorem certified_trim {a b : O.Index} (step : O.before a b) :
    (certifiedFlow (O := O) (theory := theory) (base := base) b).reindex (J := closed O a)
      (O.closedInclusion (.inr step)) (fun proof => proof) = certifiedFlow (O := O) (theory := theory) (base := base) a :=
  Windows.normalize_trim step (windows_agree (O := O) (theory := theory) (base := base) step)
    (funext (fun point => stage_at_label (O := O) (theory := theory) (base := base) point)) (funext (fun point => stage_at_label (O := O) (theory := theory) (base := base) point))

def advance {a b : O.Index} (step : O.atOrBefore a b) :
    StageArrow (stage (O := O) (theory := theory) (base := base) a) (stage (O := O) (theory := theory) (base := base) b) :=
  (certifiedFlow (O := O) (theory := theory) (base := base) b).advance (a := ⟨a, step⟩) (b := upperPoint O b) step

theorem agrees_in_cut {a b cut : O.Index} (step : O.atOrBefore a b) (next : O.atOrBefore b cut) :
    advance (O := O) (theory := theory) (base := base) step =
      (certifiedFlow (O := O) (theory := theory) (base := base) cut).advance (a := ⟨a, O.before_trans step next⟩) (b := ⟨b, next⟩) step := by
  rcases next with equal | less
  · subst cut
    rfl
  · exact (congrArg (fun flow => flow.advance (a := ⟨a, step⟩) (b := upperPoint O b) step)
      (certified_trim (O := O) (theory := theory) (base := base) less)).symm

/-- The locally constructed cuts assemble into the actual directed
    diagram over the original well-founded order. -/
def history (start : O.Index) : History theory (O.directed start) where
  stages := stage (O := O) (theory := theory) (base := base)
  advance := advance (O := O) (theory := theory) (base := base)
  advance_id a := (certifiedFlow (O := O) (theory := theory) (base := base) a).identity (upperPoint O a)
  advance_comp {a b c} first next :=
    (congrArg (fun map => map.thenDo (advance (O := O) (theory := theory) (base := base) next))
      (agrees_in_cut (O := O) (theory := theory) (base := base) first next)).trans
        ((certifiedFlow (O := O) (theory := theory) (base := base) c).compose (a := ⟨a, O.before_trans first next⟩)
          (b := ⟨b, next⟩) (c := upperPoint O c) first next)

private theorem priorLaw (cut : O.Index) :
    PriorCoherent (fun step (window : Window O _ theory) => window.trim step)
      (fun a (_ : O.before a cut) => atCut (O := O) (theory := theory) (base := base) a) :=
  fun _ _ step => windows_agree (O := O) (theory := theory) (base := base) step

theorem cut_equation (cut : O.Index) :
    atCut (O := O) (theory := theory) (base := base) cut =
      Windows.extendWindow (fun a (_ : O.before a cut) => atCut (O := O) (theory := theory) (base := base) a)
        (priorLaw (O := O) (theory := theory) (base := base) cut) base := by
  unfold atCut CoherentExtension.build
  rw [WellFounded.fix_eq]
  rfl

/-- A cut without predecessors is exactly the original seed attachment. -/
theorem first_stage {cut : O.Index} (noBefore : ¬ Nonempty {a : O.Index // O.before a cut}) :
    stage (O := O) (theory := theory) (base := base) cut = base := by
  unfold stage
  rw [cut_equation (O := O) (theory := theory) (base := base) cut]
  unfold Windows.extendWindow
  rw [dite_eq_right noBefore]

def strictPredecessors (cut : O.Index) (hasEarlier : Nonempty {a : O.Index // O.before a cut}) :
    History theory (O.predecessors cut (Classical.choice hasEarlier)) :=
  Windows.earlierHistory (fun a (_ : O.before a cut) => atCut (O := O) (theory := theory) (base := base) a)
    (priorLaw (O := O) (theory := theory) (base := base) cut) (Classical.choice hasEarlier)

/-- At each nonempty cut the construction performs the actual
    attachment on its entire directed predecessor history. -/
theorem stage_from_predecessors (cut : O.Index) (hasEarlier : Nonempty {a : O.Index // O.before a cut}) :
    stage (O := O) (theory := theory) (base := base) cut = (strictPredecessors (O := O) (theory := theory) (base := base) cut hasEarlier).attach := by
  classical
  unfold stage
  rw [cut_equation (O := O) (theory := theory) (base := base) cut]
  unfold Windows.extendWindow
  rw [dite_eq_left hasEarlier]
  have label : O.closedToTop cut (upperPoint O cut) = none := by
    unfold OrdinalShape.closedToTop
    exact dite_eq_left rfl
  exact congrArg (Top.attach (strictPredecessors (O := O) (theory := theory) (base := base) cut hasEarlier)).stages label

private theorem topLabel (cut : O.Index) : O.closedToTop cut (upperPoint O cut) = none := by
  classical
  unfold OrdinalShape.closedToTop
  exact dite_eq_left rfl

private theorem relabel_flow {cut : O.Index} {window : Window O cut theory}
    {states : O.Closed cut → Stage theory} (same : window.stages = states)
    {a b : O.Closed cut} (step : O.atOrBefore a.val b.val) :
    HEq ((window.flow.changeStages same).advance step) (window.flow.advance step) := by
  cases same
  rfl

private theorem advance_eq_window {cut : O.Index} {first next : Window O cut theory} (same : first = next)
    {a b : O.Closed cut} (step : O.atOrBefore a.val b.val) :
    HEq (first.flow.advance step) (next.flow.advance step) := by
  cases same
  rfl

private theorem advance_eq_labels {I : DirectedStages.{u}} (past : History theory I)
    {a b a' b'} (first : a = a') (next : b = b') (step : I.reaches a b) (step' : I.reaches a' b') :
    HEq (past.advance step) (past.advance step') := by
  cases first
  cases next
  rfl

/-- The maps into a new cut are the actual inclusions of the predecessor
    attachment, prior to merely changing the names of the endpoint stages. -/
theorem advance_from_predecessor {cut : O.Index} (hasEarlier : Nonempty {a : O.Index // O.before a cut})
    (a : {a : O.Index // O.before a cut}) :
    HEq (advance (O := O) (theory := theory) (base := base) (.inr a.property))
      ((strictPredecessors (O := O) (theory := theory) (base := base) cut hasEarlier).includeStage a) := by
  let source := (⟨a.val, Or.inr a.property⟩ : O.Closed cut)
  let next := upperPoint O cut
  let previous := strictPredecessors (O := O) (theory := theory) (base := base) cut hasEarlier
  let new := Top.attach previous
  have window : atCut (O := O) (theory := theory) (base := base) cut =
      Windows.present new (O.closedToTop cut) (O.closedToTop_monotone cut (Classical.choice hasEarlier)) := by
    rw [cut_equation (O := O) (theory := theory) (base := base) cut]
    unfold Windows.extendWindow
    rw [dite_eq_left hasEarlier]
    rfl
  have labelOld : O.closedToTop cut source = some a := O.closedToTop_strict cut source a.property
  exact (relabel_flow (theory := theory) (O := O)
    (funext (fun point => stage_at_label (O := O) (theory := theory) (base := base) point))
    (a := source) (b := next) (.inr a.property)).trans
      ((advance_eq_window (theory := theory) (O := O) window (a := source) (b := next) (.inr a.property)).trans
        (advance_eq_labels (theory := theory) new labelOld (topLabel (O := O) cut) _ True.intro))

theorem previous_advance {cut : O.Index} (hasEarlier : Nonempty {a : O.Index // O.before a cut})
    {a b : {a : O.Index // O.before a cut}} (step : O.atOrBefore a.val b.val) :
    (strictPredecessors (O := O) (theory := theory) (base := base) cut hasEarlier).advance step =
      advance (O := O) (theory := theory) (base := base) step :=
  rfl

end FromStage

variable (O) (theory) (initial : Object A)

abbrev assembly := FromStage.assembly (O := O) theory (first theory initial)
abbrev atCut (cut : O.Index) := FromStage.atCut (O := O) theory (first theory initial) cut

theorem windows_agree {a b : O.Index} (less : O.before a b) :
    (atCut (O := O) theory initial b).trim less = atCut (O := O) theory initial a :=
  FromStage.windows_agree (O := O) theory (first theory initial) less

abbrev stage (cut : O.Index) : Stage theory := FromStage.stage (O := O) theory (first theory initial) cut

theorem stage_at_label {cut : O.Index} (point : O.Closed cut) :
    (atCut (O := O) theory initial cut).stages point = stage (O := O) theory initial point.val :=
  FromStage.stage_at_label (O := O) theory (first theory initial) point

abbrev advance {a b : O.Index} (step : O.atOrBefore a b) :=
  FromStage.advance (O := O) theory (first theory initial) step

abbrev history (start : O.Index) := FromStage.history (O := O) theory (first theory initial) start

theorem first_stage {cut : O.Index} (noBefore : ¬ Nonempty {a : O.Index // O.before a cut}) :
    stage (O := O) theory initial cut = first theory initial :=
  FromStage.first_stage (O := O) theory (first theory initial) noBefore

abbrev strictPredecessors (cut : O.Index) (hasEarlier : Nonempty {a : O.Index // O.before a cut}) :=
  FromStage.strictPredecessors (O := O) theory (first theory initial) cut hasEarlier

theorem stage_from_predecessors (cut : O.Index) (hasEarlier : Nonempty {a : O.Index // O.before a cut}) :
    stage (O := O) theory initial cut = (strictPredecessors (O := O) theory initial cut hasEarlier).attach :=
  FromStage.stage_from_predecessors (O := O) theory (first theory initial) cut hasEarlier

theorem advance_from_predecessor {cut : O.Index} (hasEarlier : Nonempty {a : O.Index // O.before a cut})
    (a : {a : O.Index // O.before a cut}) :
    HEq (advance (O := O) theory initial (.inr a.property))
      ((strictPredecessors (O := O) theory initial cut hasEarlier).includeStage a) :=
  FromStage.advance_from_predecessor (O := O) theory (first theory initial) hasEarlier a

theorem previous_advance {cut : O.Index} (hasEarlier : Nonempty {a : O.Index // O.before a cut})
    {a b : {a : O.Index // O.before a cut}} (step : O.atOrBefore a.val b.val) :
    (strictPredecessors (O := O) theory initial cut hasEarlier).advance step = advance (O := O) theory initial step :=
  FromStage.previous_advance (O := O) theory (first theory initial) hasEarlier step

end Order
end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal
