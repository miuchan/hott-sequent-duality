import CubicalPrincipalMatchingGlobalSaturation

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {Stages : DirectedStages.{m}} {J : SortCategory.{m,m}}
  {C : DiagramChain.{m,m,m,m} Stages J} {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
  {O : OrdinalShape.{m}}

namespace ScheduledTarget

def composeMap {A B Y : Diagram.{m,m,m} J} (first : DiagramMap A B) (next : DiagramMap B Y) :
    DiagramMap A Y where
  component i := (first.component i).thenMap (next.component i)
  commutes arrow value := (next.commutes arrow ((first.component _).apply value)).trans
    (congrArg (next.component _).apply (first.commutes arrow value))

def composeRows {A B Y : Diagram.{m,m,m} J}
    {source : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R A}
    {middle : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R B}
    {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    {first : DiagramMap A B} {next : DiagramMap B Y}
    (carry : DemandInterpretation.Map source middle first)
    (receive : DemandInterpretation.Map middle target next) :
    DemandInterpretation.Map source target (composeMap first next) where
  row prior := receive.row (carry.row prior)
  input prior slot := (receive.input (carry.row prior) slot).trans
    (congrArg (next.component _).apply (carry.input prior slot))
  output prior := (receive.output (carry.row prior)).trans
    (congrArg (next.component _).apply (carry.output prior))

variable {X Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

/-- All new roots are assigned outputs, so rows and agreement on the
    preceding carrier determine a map out of the stage quotient. -/
theorem successor_unique (functional : LedgerIteration.TargetEvaluation.Functional target)
    (step : LedgerStep.{m,m,m,m,m,m,m,m,m,m} R X)
    (charts : Equations (StageAttachment.diagram step.oldRows step.ready))
    {f g : DiagramMap (step.next charts) Y}
    (fRows : DemandInterpretation.Map (step.afterInterpretation charts) target f)
    (gRows : DemandInterpretation.Map (step.afterInterpretation charts) target g)
    (old : ∀ i d (value : (X.carrier i).At d),
      (f.component i).apply (((step.transition charts).component i).apply value) =
        (g.component i).apply (((step.transition charts).component i).apply value)) : f = g := by
  let quotient := StageAttachment.stageCongruence step.oldRows step.ready (step.seeds charts)
  let project := quotient.project
  let base := composeMap (step.transition charts) g
  let atRoots : StageAttachment.TargetRoots step.oldRows step.ready Y := fun request =>
    let i := R.outputSort request.operation
    (g.component i).apply ((project.component i).apply
      (StageAttachment.root step.oldRows step.ready request.operation request.arguments request.admitted))
  let canonical := StageAttachment.extendTo step.oldRows step.ready base atRoots
  have fromFirst : composeMap project f = canonical := by
    apply StageAttachment.extend_unique
    · exact old
    · intro request
      let fresh : (step.afterInterpretation charts).Row request.operation :=
        Sum.inr ⟨request.arguments, request.admitted⟩
      have matchesInputs : ∀ slot, target.input (fRows.row fresh) slot = target.input (gRows.row fresh) slot := by
        intro slot
        exact (fRows.input fresh slot).trans
          ((old _ _ (request.arguments slot)).trans (gRows.input fresh slot).symm)
      exact (fRows.output fresh).symm.trans
        ((functional (fRows.row fresh) (gRows.row fresh) matchesInputs).trans (gRows.output fresh))
  have fromLast : composeMap project g = canonical := by
    exact StageAttachment.extend_unique step.oldRows step.ready base atRoots
      (composeMap project g) (fun _ _ _ => rfl) (fun _ => rfl)
  have same := fromFirst.trans fromLast.symm
  exact quotient.liftMap_unique fun i d value =>
    congrArg (fun (map : DiagramMap (StageAttachment.diagram step.oldRows step.ready) Y) =>
      (map.component i).apply value) same

variable {PStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} PStages J}

/-- At a processing cut, agreement on the incoming predecessor maps gives
    agreement on their actual colimit before the new tags are attached. -/
theorem processing_unique (functional : LedgerIteration.TargetEvaluation.Functional target)
    (past : LedgerHistory R P) (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (charts : Equations (StageAttachment.diagram (past.limitState templates).oldRows
      (past.limitState templates).ready))
    {f g : DiagramMap ((past.limitState templates).next charts) Y}
    (fRows : DemandInterpretation.Map ((past.limitState templates).afterInterpretation charts) target f)
    (gRows : DemandInterpretation.Map ((past.limitState templates).afterInterpretation charts) target g)
    (agrees : ∀ a i d (value : ((P.stage a).carrier i).At d),
      (f.component i).apply (((past.processingIncoming templates charts).cone.maps a).component i |>.apply value) =
        (g.component i).apply (((past.processingIncoming templates charts).cone.maps a).component i |>.apply value)) :
    f = g := by
  apply successor_unique target functional (past.limitState templates) charts fRows gRows
  intro i d value
  obtain ⟨a, original, same⟩ := P.represented value
  exact same ▸ agrees a i d original

end ScheduledTarget

namespace ClosedHistory

/-- Pointwise agreement on the strict predecessor maps determines a
    row-preserving map at the tip. -/
def Determined {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    {cut : O.Index} (history : ClosedHistory (R := R) O cut) : Prop :=
  ∀ (f g : DiagramMap (history.state ⟨cut, O.before_refl cut⟩).carrier Y),
    DemandInterpretation.Map (history.state ⟨cut, O.before_refl cut⟩).live.records target f →
    DemandInterpretation.Map (history.state ⟨cut, O.before_refl cut⟩).live.records target g →
    (∀ (prior : {a : O.Index // O.before a cut}) i d
        (value : ((history.state ⟨prior.val, .inr prior.property⟩).carrier.carrier i).At d),
      (f.component i).apply
          ((history.flow.advance (a := ⟨prior.val, .inr prior.property⟩)
            (b := ⟨cut, O.before_refl cut⟩) (.inr prior.property)).component i |>.apply value) =
        (g.component i).apply
          ((history.flow.advance (a := ⟨prior.val, .inr prior.property⟩)
            (b := ⟨cut, O.before_refl cut⟩) (.inr prior.property)).component i |>.apply value)) →
    f = g

theorem determined_presented {Y : Diagram.{m,m,m} J}
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)
    {PStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} PStages J}
    (history : LedgerHistory R P) {cut : O.Index}
    (labels : O.Closed cut → PStages.Stage)
    (monotone : ∀ {a b}, O.atOrBefore a.val b.val → PStages.reaches (labels a) (labels b))
    (port : {a : O.Index // O.before a cut} → PStages.Stage) (tip : PStages.Stage)
    (route : ∀ p, PStages.reaches (port p) tip)
    (fromEq : ∀ p, labels ⟨p.val, .inr p.property⟩ = port p)
    (tipEq : labels ⟨cut, O.before_refl cut⟩ = tip)
    (uniqueAtTip : ∀ (f g : DiagramMap (P.stage tip) Y),
      DemandInterpretation.Map (history.live tip).records target f →
      DemandInterpretation.Map (history.live tip).records target g →
      (∀ p i d (value : ((P.stage (port p)).carrier i).At d),
        (f.component i).apply (((P.advance (route p)).component i).apply value) =
          (g.component i).apply (((P.advance (route p)).component i).apply value)) →
      f = g) :
    (presented history labels monotone).Determined target := by
  subst tip
  have eq : port = fun p => labels ⟨p.val, .inr p.property⟩ := funext fun p => (fromEq p).symm
  subst port
  exact uniqueAtTip

end ClosedHistory

namespace PredecessorFamily

variable {cut : O.Index} (data : PredecessorFamily (R := R) O cut)
  (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
  (charts : Equations (StageAttachment.diagram (data.history.limitState templates).oldRows
      (data.history.limitState templates).ready))
  {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

theorem processed_determined (functional : LedgerIteration.TargetEvaluation.Functional target) :
    (data.processed templates charts).Determined target := by
  let incoming := data.history.processingIncoming templates charts
  let enlarged := data.history.addTop incoming
  have top : O.closedToTop cut ⟨cut, O.before_refl cut⟩ = none := by
    classical
    simp [OrdinalShape.closedToTop]
  exact ClosedHistory.determined_presented target enlarged (O.closedToTop cut)
    (O.closedToTop_monotone cut data.start) (fun p => some p) none
    (fun p => (O.predecessors cut data.start).reaches_top (some p))
    (fun p => O.closedToTop_strict cut ⟨p.val, .inr p.property⟩ p.property) top
    (fun f g fRows gRows agrees => ScheduledTarget.processing_unique target functional data.history
      templates charts fRows gRows agrees)

end PredecessorFamily

namespace ScheduledTarget

variable (O : OrdinalShape.{m}) (seed : LedgerIteration.State R)
  (charts : LedgerIteration.Charts (R := R)) (start : O.Index)
  {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

noncomputable abbrev actual := ScheduledLedger.history O seed charts start

theorem actual_determined (functional : LedgerIteration.TargetEvaluation.Functional target)
    (cut : O.Index) (inhabited : Nonempty {a : O.Index // O.before a cut})
    (f g : DiagramMap (((ScheduledLedger.rule O seed charts).chain start).stage cut) Y)
    (fRows : DemandInterpretation.Map ((actual O seed charts start).live cut).records target f)
    (gRows : DemandInterpretation.Map ((actual O seed charts start).live cut).records target g)
    (agrees : ∀ a (before : O.before a cut) i d
        (value : ((((ScheduledLedger.rule O seed charts).chain start).stage a).carrier i).At d),
      (f.component i).apply ((((ScheduledLedger.rule O seed charts).chain start).advance (.inr before)).component i |>.apply value) =
        (g.component i).apply ((((ScheduledLedger.rule O seed charts).chain start).advance (.inr before)).component i |>.apply value)) :
    f = g := by
  let rule := ScheduledLedger.rule O seed charts
  let normalized : ClosedHistory (R := R) O cut := ⟨fun point => rule.state point.val, rule.chart cut⟩
  let data : PredecessorFamily (R := R) O cut :=
    ⟨ScheduledLedger.builtPast O seed charts cut, ScheduledLedger.built_coherent O seed charts cut,
      Classical.choice inhabited⟩
  let limit : LedgerIteration.State R := ⟨data.chain.colimit, data.history.limitState seed.live.templates⟩
  have same : normalized = data.processed seed.live.templates (charts limit) :=
    (ClosedHistory.normalized_eq _ _ (funext rule.local_state)).trans
      (ScheduledLedger.processed_at_cut O seed charts cut inhabited)
  have determ : normalized.Determined target :=
    (congrArg (fun historyAtCut => historyAtCut.Determined target) same).mpr
      (data.processed_determined seed.live.templates (charts limit) target functional)
  exact determ f g fRows gRows (fun prior i d value => agrees prior.val prior.property i d value)

noncomputable abbrev carrierChain := (ScheduledLedger.rule O seed charts).chain start

/-- At a least cut, the constructed stage is precisely the prepared seed. -/
theorem initial_state (least : ∀ a, O.atOrBefore start a) :
    (ScheduledLedger.rule O seed charts).state start = LedgerIteration.prepare seed := by
  classical
  have empty : ¬ Nonempty {a : O.Index // O.before a start} := by
    rintro ⟨⟨earlier, before⟩⟩
    rcases least earlier with same | later
    · have impossible : O.before start start := (congrArg (fun q => O.before q start) same).mpr before
      exact O.no_self start impossible
    · exact O.no_self start (O.trans later before)
  have same : (ScheduledLedger.rule O seed charts).closedAt start = ScheduledLedger.seedClosed O start seed := by
    rw [ScheduledLedger.closedAt_eq_attach]
    unfold ScheduledLedger.attach
    rw [dite_eq_right empty]
  exact congrArg (fun value : ClosedHistory (R := R) O start => value.state ⟨start, O.before_refl start⟩) same

/-- A map at an actual scheduled stage is determined by its row behavior
    and its restriction under the least stage. No compatible cocone into
    the target is assumed. -/
theorem unique_at_stage (least : ∀ a, O.atOrBefore start a)
    (functional : LedgerIteration.TargetEvaluation.Functional target) (cut : O.Index) :
    ∀ (f g : DiagramMap ((carrierChain O seed charts start).stage cut) Y),
      DemandInterpretation.Map ((actual O seed charts start).live cut).records target f →
      DemandInterpretation.Map ((actual O seed charts start).live cut).records target g →
      (∀ i d (value : (((carrierChain O seed charts start).stage start).carrier i).At d),
        (f.component i).apply (((carrierChain O seed charts start).advance (least cut)).component i |>.apply value) =
          (g.component i).apply (((carrierChain O seed charts start).advance (least cut)).component i |>.apply value)) →
      f = g := by
  refine O.wellFounded.induction (C := fun a =>
      ∀ (f g : DiagramMap ((carrierChain O seed charts start).stage a) Y),
        DemandInterpretation.Map ((actual O seed charts start).live a).records target f →
        DemandInterpretation.Map ((actual O seed charts start).live a).records target g →
        (∀ i d (value : (((carrierChain O seed charts start).stage start).carrier i).At d),
          (f.component i).apply (((carrierChain O seed charts start).advance (least a)).component i |>.apply value) =
            (g.component i).apply (((carrierChain O seed charts start).advance (least a)).component i |>.apply value)) →
        f = g) cut ?_
  intro a ih f g fRows gRows onSeed
  by_cases inhabited : Nonempty {prior : O.Index // O.before prior a}
  · apply actual_determined O seed charts start target functional a inhabited f g fRows gRows
    intro prior earlier i d value
    let chain := carrierChain O seed charts start
    let move : DiagramMap (chain.stage prior) (chain.stage a) := chain.advance (Or.inr earlier)
    let rowMap := (actual O seed charts start).transports (Or.inr earlier)
    have same : composeMap move f = composeMap move g := by
      apply ih prior earlier (composeMap move f) (composeMap move g)
        (composeRows rowMap fRows) (composeRows rowMap gRows)
      intro sort cube baseValue
      have composite := chain.compose (least prior) (Or.inr earlier) baseValue
      exact (congrArg (f.component sort).apply composite).trans
        ((onSeed sort cube baseValue).trans ((congrArg (g.component sort).apply composite).symm))
    exact congrArg (fun (map : DiagramMap (chain.stage prior) Y) => (map.component i).apply value) same
  · have same : start = a := (least a).resolve_right (fun before => inhabited ⟨⟨start, before⟩⟩)
    subst a
    apply DiagramMap.ext_components
    intro i d value
    have unchanged := (carrierChain O seed charts start).identity value
    exact (congrArg (f.component i).apply unchanged.symm).trans
      ((onSeed i d value).trans (congrArg (g.component i).apply unchanged))

/-- The inclusion of a stage preserves the row carried by that stage. -/
def inclusionRows (a : O.Index) : DemandInterpretation.Map ((actual O seed charts start).live a).records
    (actual O seed charts start).limitInterpretation ((carrierChain O seed charts start).inclusion a) where
  row row := ⟨a, row⟩
  input _ _ := rfl
  output _ := rfl

/-- Any two global row-preserving extensions with the same seed map coincide. -/
theorem unique_at_limit (least : ∀ a, O.atOrBefore start a)
    (functional : LedgerIteration.TargetEvaluation.Functional target)
    (f g : DiagramMap (carrierChain O seed charts start).colimit Y)
    (fRows : DemandInterpretation.Map (actual O seed charts start).limitInterpretation target f)
    (gRows : DemandInterpretation.Map (actual O seed charts start).limitInterpretation target g)
    (onSeed : ∀ i d (value : (((carrierChain O seed charts start).stage start).carrier i).At d),
      (f.component i).apply (((carrierChain O seed charts start).inclusion start).component i |>.apply value) =
        (g.component i).apply (((carrierChain O seed charts start).inclusion start).component i |>.apply value)) :
    f = g := by
  let chain := carrierChain O seed charts start
  have compare : ∀ a : O.Index, composeMap (chain.inclusion a) f = composeMap (chain.inclusion a) g := by
    intro a
    apply unique_at_stage O seed charts start target least functional a
      (composeMap (chain.inclusion a) f) (composeMap (chain.inclusion a) g)
      (composeRows (inclusionRows O seed charts start a) fRows)
      (composeRows (inclusionRows O seed charts start a) gRows)
    intro i d value
    have included := chain.include_move (least a) value
    exact (congrArg (f.component i).apply included).trans
      ((onSeed i d value).trans (congrArg (g.component i).apply included.symm))
  apply DiagramMap.ext_components
  intro i d value
  obtain ⟨a, original, represented⟩ := chain.represented value
  exact represented ▸ congrArg (fun (map : DiagramMap (chain.stage a) Y) => (map.component i).apply original)
    (compare a)

/-- A family of stage maps requires no separate overlap condition when it
    preserves the rows and is based at the same seed. -/
structure SeededStages (least : ∀ a, O.atOrBefore start a)
    (base : DiagramMap ((carrierChain O seed charts start).stage start) Y) where
  maps : ∀ a, DiagramMap ((carrierChain O seed charts start).stage a) Y
  rows : ∀ a, DemandInterpretation.Map ((actual O seed charts start).live a).records target (maps a)
  sound : ∀ a {scope : DemandScope.{m,m,m} J} {env : scope.Env ((carrierChain O seed charts start).stage a)}
      {test : DemandTest R scope},
    ((actual O seed charts start).live a).prior.records env test → test.Holds target (env.map (maps a))
  based : ∀ a i d (value : (((carrierChain O seed charts start).stage start).carrier i).At d),
    ((maps a).component i).apply (((carrierChain O seed charts start).advance (least a)).component i |>.apply value) =
      (base.component i).apply value

namespace SeededStages

variable {O seed charts start target} {least : ∀ a, O.atOrBefore start a}
    {base : DiagramMap ((carrierChain O seed charts start).stage start) Y}
    (family : SeededStages O seed charts start target least base)
    (functional : LedgerIteration.TargetEvaluation.Functional target)

include functional in
theorem compatible {a b} (step : O.atOrBefore a b) {i d}
    (value : (((carrierChain O seed charts start).stage a).carrier i).At d) :
    ((family.maps b).component i).apply (((carrierChain O seed charts start).advance step).component i |>.apply value) =
      ((family.maps a).component i).apply value := by
  let chain := carrierChain O seed charts start
  let move := chain.advance step
  let rowMap := (actual O seed charts start).transports step
  have agree : composeMap move (family.maps b) = family.maps a := by
    apply unique_at_stage O seed charts start target least functional a
      (composeMap move (family.maps b)) (family.maps a)
      (composeRows rowMap (family.rows b)) (family.rows a)
    intro sort cube v
    exact (congrArg ((family.maps b).component sort).apply (chain.compose (least a) step v)).trans
      ((family.based b sort cube v).trans (family.based a sort cube v).symm)
  exact congrArg (fun (map : DiagramMap (chain.stage a) Y) => (map.component i).apply value) agree

def toCocone : (actual O seed charts start).TargetCone target where
  carriers :=
    { maps := family.maps
      compatible := fun step value => family.compatible functional step value }
  receives := family.rows
  sound a {_ _ _} known := family.sound a known

end SeededStages

end ScheduledTarget

namespace LedgerHistory.TargetCone

variable {PStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} PStages J}
    {past : LedgerHistory R P} {Y : Diagram.{m,m,m} J}
    {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    (cone : past.TargetCone target) (templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R)
    (full : LedgerIteration.FullTarget target templates)

def limitStage : LedgerIteration.State R := ⟨P.colimit, past.limitState templates⟩

def soundStage : LedgerIteration.SoundStage (limitStage (past := past) templates) target where
  map := cone.carriers.factor
  rows := cone.factorRows
  sound {_ _ _} known := cone.sound_limit templates full.reverse known

/-- The actual processed step extends any compatible predecessor target
    cocone, provided its target validates the supplied chart equations. -/
noncomputable def process (select : LedgerIteration.Charts (R := R))
    (chartSound : (cone.soundStage templates full).SoundCharts (select (limitStage (past := past) templates))) :
    LedgerIteration.SoundStage (LedgerIteration.nextState select (limitStage (past := past) templates)) target :=
  (cone.soundStage templates full).successor full select chartSound

theorem process_agrees (select : LedgerIteration.Charts (R := R))
    (chartSound : (cone.soundStage templates full).SoundCharts (select (limitStage (past := past) templates)))
    {a i d} (value : ((P.stage a).carrier i).At d) :
    ((cone.process templates full select chartSound).map.component i).apply
      (((past.processingIncoming templates (select (limitStage (past := past) templates))).cone.maps a).component i |>.apply value) =
        ((cone.carriers.maps a).component i).apply value :=
  ((cone.soundStage templates full).successor_agrees full select chartSound (((P.inclusion a).component i).apply value)).trans
    (cone.carriers.factor_include value)

end LedgerHistory.TargetCone

namespace ScheduledTarget

def castMap {first last : LedgerIteration.State R} (same : first = last) : DiagramMap first.carrier last.carrier := by
  cases same
  exact { component := fun i => Map.identityMap (first.carrier.carrier i), commutes := fun _ _ => rfl }

def castSound {Y : Diagram.{m,m,m} J} {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    {first last : LedgerIteration.State R} (same : first = last)
    (maps : LedgerIteration.SoundStage first target) : LedgerIteration.SoundStage last target :=
  same ▸ maps

theorem castSound_value {Y : Diagram.{m,m,m} J} {target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
    {first last : LedgerIteration.State R} (same : first = last) (maps : LedgerIteration.SoundStage first target)
    {i d} (value : (first.carrier.carrier i).At d) :
    ((castSound same maps).map.component i).apply (((castMap same).component i).apply value) =
      (maps.map.component i).apply value := by
  cases same
  rfl

theorem cast_back {first last : LedgerIteration.State R} (same : first = last) {i d}
    (value : (last.carrier.carrier i).At d) :
    ((castMap same).component i).apply (((castMap same.symm).component i).apply value) = value := by
  cases same
  rfl

theorem changed_flow_commutes {cut : O.Index} {source target : O.Closed cut → LedgerIteration.State R}
    (same : source = target) (flow : PrefixFlow O cut source) {a b : O.Closed cut} (move : O.atOrBefore a.val b.val)
    {i d} (value : ((source a).carrier.carrier i).At d) :
    ((castMap (congrFun same b)).component i).apply ((flow.advance (a := a) (b := b) move).component i |>.apply value) =
    (((flow.changeStates same).advance (a := a) (b := b) move).component i).apply
      (((castMap (congrFun same a)).component i).apply value) := by
  cases same
  rfl

theorem changeStates_twice {cut : O.Index} {A B D : O.Closed cut → LedgerIteration.State R}
    (flow : PrefixFlow O cut A) (first : A = B) (next : B = D) :
    (flow.changeStates first).changeStates next = flow.changeStates (first.trans next) := by
  cases first
  cases next
  rfl

variable (O : OrdinalShape.{m}) (seed : LedgerIteration.State R)
    (charts : LedgerIteration.Charts (R := R))

noncomputable def predecessorsAt (cut : O.Index) (available : Nonempty {prior : O.Index // O.before prior cut}) :
    PredecessorFamily (R := R) O cut :=
  ⟨ScheduledLedger.builtPast O seed charts cut, ScheduledLedger.built_coherent O seed charts cut,
    Classical.choice available⟩

variable (start : O.Index) {cut : O.Index} (available : Nonempty {prior : O.Index // O.before prior cut})

theorem predecessor_state_eq (a : (predecessorsAt O seed charts cut available).Position) :
    (predecessorsAt O seed charts cut available).namedState a.val = (ScheduledLedger.rule O seed charts).state a.val :=
  (predecessorsAt O seed charts cut available).namedState_at a

theorem predecessor_chart_eq (b : (predecessorsAt O seed charts cut available).Position) :
    ((predecessorsAt O seed charts cut available).chart b).changeStates
      (funext fun point => predecessor_state_eq O seed charts available (OrdinalShape.earlierLabel b.property point)) =
      (ScheduledLedger.rule O seed charts).chart b.val :=
  (changeStates_twice _ _ _)

theorem predecessor_move {a b : (predecessorsAt O seed charts cut available).Position}
    (step : O.atOrBefore a.val b.val) {i d}
    (value : (((predecessorsAt O seed charts cut available).chain.stage a).carrier i).At d) :
    ((castMap (predecessor_state_eq O seed charts available b)).component i).apply
        (((predecessorsAt O seed charts cut available).chain.advance step).component i |>.apply value) =
      (((carrierChain O seed charts start).advance step).component i).apply
        (((castMap (predecessor_state_eq O seed charts available a)).component i).apply value) := by
  let data := predecessorsAt O seed charts cut available
  let x : O.Closed b.val := ⟨a.val, step⟩
  let y : O.Closed b.val := ⟨b.val, O.before_refl b.val⟩
  let normalized := funext fun point => predecessor_state_eq O seed charts available (OrdinalShape.earlierLabel b.property point)
  have move := changed_flow_commutes normalized (data.chart b) (a := x) (b := y) step value
  rw [predecessor_chart_eq O seed charts available b] at move
  exact move

theorem cast_twice {first middle last : LedgerIteration.State R} (a : first = middle) (b : middle = last)
    {i d} (value : (first.carrier.carrier i).At d) :
    ((castMap b).component i).apply (((castMap a).component i).apply value) =
      ((castMap (a.trans b)).component i).apply value := by
  cases a
  cases b
  rfl

theorem normalized_same {cut : O.Index} {first last : ClosedHistory (R := R) O cut}
    (agrees : first = last) (named : O.Closed cut → LedgerIteration.State R)
    (firstEq : first.state = named) (lastEq : last.state = named) :
    first.flow.changeStates firstEq = last.flow.changeStates lastEq := by
  cases agrees
  rfl

private def viewedState {PStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} PStages J}
    (history : LedgerHistory R P) (a : PStages.Stage) : LedgerIteration.State R :=
  ⟨P.stage a, history.live a⟩

theorem presented_cast {PStages : DirectedStages.{m}} {P : DiagramChain.{m,m,m,m} PStages J}
    (history : LedgerHistory R P) {cut : O.Index} (labels : O.Closed cut → PStages.Stage)
    (monotone : ∀ {a b}, O.atOrBefore a.val b.val → PStages.reaches (labels a) (labels b))
    {a b : O.Closed cut} (step : O.atOrBefore a.val b.val)
    {p q : PStages.Stage} (pEq : labels a = p) (qEq : labels b = q) (route : PStages.reaches p q)
    {i d} (value : (viewedState history (labels a)).carrier.carrier i |>.At d) :
    ((castMap (congrArg (viewedState history) qEq)).component i).apply
      (((ClosedHistory.presented history labels monotone).flow.advance (a := a) (b := b) step).component i |>.apply value) =
    ((P.advance route).component i).apply (((castMap (congrArg (viewedState history) pEq)).component i).apply value) := by
  subst p
  subst q
  rfl

noncomputable def cutLimit (cut : O.Index) (available : Nonempty {prior : O.Index // O.before prior cut}) :
    LedgerIteration.State R :=
  let data := predecessorsAt O seed charts cut available
  ⟨data.chain.colimit, data.history.limitState seed.live.templates⟩

noncomputable def cutTip (cut : O.Index) (available : Nonempty {prior : O.Index // O.before prior cut}) :
    LedgerIteration.State R :=
  LedgerIteration.nextState charts (cutLimit O seed charts cut available)

noncomputable def cutIncoming (cut : O.Index) (available : Nonempty {prior : O.Index // O.before prior cut}) :=
  let data := predecessorsAt O seed charts cut available
  data.history.processingIncoming seed.live.templates (charts (cutLimit O seed charts cut available))

theorem cut_tip_eq :
    cutTip O seed charts cut available = (ScheduledLedger.rule O seed charts).state cut := by
  let data := predecessorsAt O seed charts cut available
  let limit := cutLimit O seed charts cut available
  have tip := ScheduledLedger.ProcessedCut.tip_eq data seed.live.templates (charts limit)
  have processed := ScheduledLedger.processed_at_cut O seed charts cut available
  exact tip.symm.trans (congrArg (fun H : ClosedHistory (R := R) O cut => H.state ⟨cut, O.before_refl cut⟩)
    processed).symm

theorem cut_incoming_move (a : (predecessorsAt O seed charts cut available).Position) {i d}
    (value : (((predecessorsAt O seed charts cut available).chain.stage a).carrier i).At d) :
    ((castMap (cut_tip_eq O seed charts available)).component i).apply
        ((((cutIncoming O seed charts cut available).cone.maps a).component i).apply value) =
      (((carrierChain O seed charts start).advance (.inr a.property)).component i).apply
        (((castMap (predecessor_state_eq O seed charts available a)).component i).apply value) := by
  let data := predecessorsAt O seed charts cut available
  let incoming := cutIncoming O seed charts cut available
  let added := data.history.addTop incoming
  let chartEquations := charts (cutLimit O seed charts cut available)
  let flowCut := data.processed seed.live.templates chartEquations
  let x : O.Closed cut := ⟨a.val, .inr a.property⟩
  let y : O.Closed cut := ⟨cut, O.before_refl cut⟩
  have closedEq : (ScheduledLedger.rule O seed charts).closedAt cut = flowCut :=
    ScheduledLedger.processed_at_cut O seed charts cut available
  have normalized : flowCut.state = fun point => (ScheduledLedger.rule O seed charts).state point.val :=
    funext fun point => (congrArg (fun h : ClosedHistory (R := R) O cut => h.state point) closedEq).symm.trans
      ((ScheduledLedger.rule O seed charts).local_state point)
  have chartEq : flowCut.flow.changeStates normalized = (ScheduledLedger.rule O seed charts).chart cut :=
    normalized_same O closedEq.symm _ normalized (funext (ScheduledLedger.rule O seed charts).local_state)
  have xEq : O.closedToTop cut x = some a := O.closedToTop_strict cut x a.property
  have yEq : O.closedToTop cut y = none := by
    classical
    simp [y, OrdinalShape.closedToTop]
  let eX : flowCut.state x = viewedState added (some a) := congrArg (viewedState added) xEq
  let eY : flowCut.state y = viewedState added none := congrArg (viewedState added) yEq
  let raw := ((castMap eX.symm).component i).apply value
  have rawEq := presented_cast O added (O.closedToTop cut) (O.closedToTop_monotone cut data.start)
    (a := x) (b := y) (.inr a.property) xEq yEq ((O.predecessors cut data.start).reaches_top (some a)) raw
  have oldRaw := cast_back eX value
  have normalizedEq := changed_flow_commutes normalized flowCut.flow (a := x) (b := y) (.inr a.property) raw
  rw [chartEq] at normalizedEq
  let oldTipEq := cut_tip_eq O seed charts available
  let priorEq := predecessor_state_eq O seed charts available a
  let flowed := ((flowCut.flow.advance (a := x) (b := y) (.inr a.property)).component i).apply raw
  have aligned : ((castMap (congrFun normalized y)).component i).apply flowed =
      (((carrierChain O seed charts start).advance (.inr a.property)).component i).apply
        (((castMap (congrFun normalized x)).component i).apply raw) := by
    exact normalizedEq
  have atRaw : ((castMap eY).component i).apply flowed = ((incoming.cone.maps a).component i).apply value := by
    exact rawEq.trans (congrArg ((incoming.cone.maps a).component i).apply oldRaw)
  have atInput : ((castMap (congrFun normalized x)).component i).apply raw =
      ((castMap priorEq).component i).apply value :=
    (cast_twice eX priorEq raw).symm.trans (congrArg ((castMap priorEq).component i).apply oldRaw)
  exact (congrArg ((castMap oldTipEq).component i).apply atRaw).symm.trans
    ((cast_twice eY oldTipEq flowed).trans
      (aligned.trans (congrArg (((carrierChain O seed charts start).advance (.inr a.property)).component i).apply atInput)))

theorem cast_back_value {first last : LedgerIteration.State R} (same : first = last)
    (maps : LedgerIteration.SoundStage last target) {i d} (value : (first.carrier.carrier i).At d) :
    ((castSound same.symm maps).map.component i).apply value =
      (maps.map.component i).apply (((castMap same).component i).apply value) := by
  cases same
  rfl

variable {Y : Diagram.{m,m,m} J} (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y)

variable (least : ∀ a, O.atOrBefore start a)
    (full : LedgerIteration.FullTarget target seed.live.templates)
    (seedMap : LedgerIteration.SoundStage seed target)

/-- The original seed map interpreted on the actual least stage. -/
noncomputable def rootMap : LedgerIteration.SoundStage ((ScheduledLedger.rule O seed charts).state start) target :=
  castSound (initial_state O seed charts start least).symm (seedMap.prepared full)

def SoundPolicy : Prop :=
  ∀ cut (available : Nonempty {prior : O.Index // O.before prior cut})
    (maps : LedgerIteration.SoundStage (cutLimit O seed charts cut available) target),
    maps.SoundCharts (charts (cutLimit O seed charts cut available))

structure BasedStage (cut : O.Index) where
  maps : LedgerIteration.SoundStage ((ScheduledLedger.rule O seed charts).state cut) target
  based : ∀ i d (value : (((carrierChain O seed charts start).stage start).carrier i).At d),
    (maps.map.component i).apply (((carrierChain O seed charts start).advance (least cut)).component i |>.apply value) =
      ((rootMap O seed charts start target least full seedMap).map.component i).apply value

namespace BasedStage

variable {O seed charts start target least full seedMap}

theorem compatible {a b} (first : BasedStage O seed charts start target least full seedMap a)
    (last : BasedStage O seed charts start target least full seedMap b) (step : O.atOrBefore a b)
    {i d} (value : (((carrierChain O seed charts start).stage a).carrier i).At d) :
    (last.maps.map.component i).apply (((carrierChain O seed charts start).advance step).component i |>.apply value) =
      (first.maps.map.component i).apply value := by
  let chain := carrierChain O seed charts start
  let move := chain.advance step
  let rowMap := (actual O seed charts start).transports step
  have agree : composeMap move last.maps.map = first.maps.map := by
    apply unique_at_stage O seed charts start target least full.functional a
      (composeMap move last.maps.map) first.maps.map (composeRows rowMap last.maps.rows) first.maps.rows
    intro sort cube v
    exact (congrArg (last.maps.map.component sort).apply (chain.compose (least a) step v)).trans
      ((last.based sort cube v).trans (first.based sort cube v).symm)
  exact congrArg (fun (map : DiagramMap (chain.stage a) Y) => (map.component i).apply value) agree

end BasedStage

noncomputable def leastStage : BasedStage O seed charts start target least full seedMap start where
  maps := rootMap O seed charts start target least full seedMap
  based i _ value :=
    congrArg ((rootMap O seed charts start target least full seedMap).map.component i).apply
      ((carrierChain O seed charts start).identity (a := start) value)

section NonemptyCut

variable (earlier : ∀ a, O.before a cut → BasedStage O seed charts start target least full seedMap a)

noncomputable def predecessorSound (a : (predecessorsAt O seed charts cut available).Position) :
    LedgerIteration.SoundStage ((predecessorsAt O seed charts cut available).namedState a.val) target :=
  castSound (predecessor_state_eq O seed charts available a).symm (earlier a.val a.property).maps

noncomputable def predecessorCone : (predecessorsAt O seed charts cut available).history.TargetCone target where
  carriers :=
    { maps := fun a => (predecessorSound (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier) a).map
      compatible := by
        intro a b i d step value
        let A := (earlier a.val a.property)
        let B := (earlier b.val b.property)
        let pEq := predecessor_state_eq O seed charts available a
        let qEq := predecessor_state_eq O seed charts available b
        exact (cast_back_value qEq B.maps _).trans
          ((congrArg (B.maps.map.component i).apply (predecessor_move O seed charts start available step value)).trans
            ((A.compatible B step (((castMap pEq).component i).apply value)).trans (cast_back_value pEq A.maps value).symm)) }
  receives a := (predecessorSound (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier) a).rows
  sound a {_ _ _} recorded :=
    (predecessorSound (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier) a).sound recorded

variable (policySound : SoundPolicy O seed charts target)

noncomputable def processingSound :
    LedgerIteration.SoundStage (cutTip O seed charts cut available) target :=
  let cone := predecessorCone (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier)
  cone.process seed.live.templates full charts (policySound cut available (cone.soundStage seed.live.templates full))

noncomputable def extendedSound :
    LedgerIteration.SoundStage ((ScheduledLedger.rule O seed charts).state cut) target :=
  castSound (cut_tip_eq O seed charts available)
    (processingSound (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier) policySound)

theorem extended_agrees {a : (predecessorsAt O seed charts cut available).Position} {i d}
    (value : ((((predecessorsAt O seed charts cut available).chain).stage a).carrier i).At d) :
    ((extendedSound (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier) policySound).map.component i).apply
        ((((carrierChain O seed charts start).advance (.inr a.property)).component i).apply
          (((castMap (predecessor_state_eq O seed charts available a)).component i).apply value)) =
      (((earlier a.val a.property).maps.map).component i).apply
        (((castMap (predecessor_state_eq O seed charts available a)).component i).apply value) := by
  let cone := predecessorCone (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier)
  let post := processingSound (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier) policySound
  let extended := extendedSound (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier) policySound
  let arriving := (((cutIncoming O seed charts cut available).cone.maps a).component i).apply value
  exact (congrArg (extended.map.component i).apply (cut_incoming_move O seed charts start available a value)).symm.trans
    ((castSound_value (cut_tip_eq O seed charts available) post arriving).trans
      ((cone.process_agrees seed.live.templates full charts
        (policySound cut available (cone.soundStage seed.live.templates full)) value).trans
          (cast_back_value (predecessor_state_eq O seed charts available a) (earlier a.val a.property).maps value)))

noncomputable def extend : BasedStage O seed charts start target least full seedMap cut where
  maps := extendedSound (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier) policySound
  based i d value := by
    let somePrior := (predecessorsAt O seed charts cut available).start
    have strict : O.before start cut := O.weak_then_strict (least somePrior.val) somePrior.property
    let a : (predecessorsAt O seed charts cut available).Position := ⟨start, strict⟩
    let equal := predecessor_state_eq O seed charts available a
    let raw := ((castMap equal.symm).component i).apply value
    have back := cast_back equal value
    let maps := (extendedSound (O := O) (seed := seed) (charts := charts) (start := start)
    (available := available) (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier) policySound).map
    let move := ((carrierChain O seed charts start).advance (least cut)).component i
    have atRaw := extended_agrees (O := O) (seed := seed) (charts := charts) (start := start)
      (cut := cut) (available := available) (target := target) (least := least) (full := full)
      (seedMap := seedMap) (earlier := earlier) policySound (a := a) raw
    have eqSeed := (earlier start strict).based i d value
    have sameSeed := (carrierChain O seed charts start).identity (a := start) value
    exact (congrArg ((maps.component i).apply ∘ move.apply) back).symm.trans
      (atRaw.trans ((congrArg ((earlier start strict).maps.map.component i).apply back).trans
        ((congrArg ((earlier start strict).maps.map.component i).apply sameSeed).symm.trans eqSeed)))

end NonemptyCut

variable (policySound : SoundPolicy O seed charts target)

/-- Compute the actual target map at every ordinal. Predecessor coherence
    is derived by uniqueness, rather than provided as a separate cocone. -/
noncomputable def targetStages : ∀ a, BasedStage O seed charts start target least full seedMap a :=
  O.wellFounded.fix fun cut earlier => by
    classical
    exact if available : Nonempty {prior : O.Index // O.before prior cut} then
      extend (O := O) (seed := seed) (charts := charts) (start := start) (cut := cut) (available := available)
        (target := target) (least := least) (full := full) (seedMap := seedMap) (earlier := earlier) policySound
    else
      have same : start = cut := (least cut).resolve_right (fun before => available ⟨⟨start, before⟩⟩)
      same ▸ leastStage O seed charts start target least full seedMap

noncomputable def targetFamily :
    SeededStages O seed charts start target least (rootMap O seed charts start target least full seedMap).map where
  maps a := (targetStages O seed charts start target least full seedMap policySound a).maps.map
  rows a := (targetStages O seed charts start target least full seedMap policySound a).maps.rows
  sound a {_ _ _} known := (targetStages O seed charts start target least full seedMap policySound a).maps.sound known
  based a := (targetStages O seed charts start target least full seedMap policySound a).based

noncomputable def targetCocone : (actual O seed charts start).TargetCone target :=
  (targetFamily O seed charts start target least full seedMap policySound).toCocone full.functional

noncomputable def targetFactor : DiagramMap (carrierChain O seed charts start).colimit Y :=
  (targetCocone O seed charts start target least full seedMap policySound).carriers.factor

noncomputable def targetFactorRows : DemandInterpretation.Map (actual O seed charts start).limitInterpretation
    target (targetFactor O seed charts start target least full seedMap policySound) :=
  (targetCocone O seed charts start target least full seedMap policySound).factorRows

theorem targetFactor_on_seed {i d} (value : (((carrierChain O seed charts start).stage start).carrier i).At d) :
    ((targetFactor O seed charts start target least full seedMap policySound).component i).apply
      (((carrierChain O seed charts start).inclusion start).component i |>.apply value) =
      ((rootMap O seed charts start target least full seedMap).map.component i).apply value := by
  let family := targetFamily O seed charts start target least full seedMap policySound
  let cone := targetCocone O seed charts start target least full seedMap policySound
  exact (cone.carriers.factor_include (a := start) (i := i) value).trans
    ((congrArg ((family.maps start).component i).apply
      ((carrierChain O seed charts start).identity (a := start) value)).symm.trans
        (family.based start i d value))

include policySound in
/-- Actual relative target maps exist and are unique among row-preserving maps
    agreeing on the seed, under sound seed and chart interpretations. -/
theorem relative_target_property :
    ∃ f : DiagramMap (carrierChain O seed charts start).colimit Y,
      Nonempty (DemandInterpretation.Map (actual O seed charts start).limitInterpretation target f) ∧
      (∀ i d (value : (((carrierChain O seed charts start).stage start).carrier i).At d),
        (f.component i).apply (((carrierChain O seed charts start).inclusion start).component i |>.apply value) =
          ((rootMap O seed charts start target least full seedMap).map.component i).apply value) ∧
      ∀ g : DiagramMap (carrierChain O seed charts start).colimit Y,
        DemandInterpretation.Map (actual O seed charts start).limitInterpretation target g →
        (∀ i d (value : (((carrierChain O seed charts start).stage start).carrier i).At d),
          (g.component i).apply (((carrierChain O seed charts start).inclusion start).component i |>.apply value) =
            ((rootMap O seed charts start target least full seedMap).map.component i).apply value) →
        g = f := by
  refine ⟨targetFactor O seed charts start target least full seedMap policySound,
    ⟨targetFactorRows O seed charts start target least full seedMap policySound⟩,
    fun _ _ value => targetFactor_on_seed O seed charts start target least full seedMap policySound value, ?_⟩
  intro g receives onSeed
  exact unique_at_limit O seed charts start target least full.functional g
    (targetFactor O seed charts start target least full seedMap policySound) receives
    (targetFactorRows O seed charts start target least full seedMap policySound)
    (fun i d value => (onSeed i d value).trans
      (targetFactor_on_seed O seed charts start target least full seedMap policySound value).symm)

section SourceModel

noncomputable abbrev limitRecords := (actual O seed charts start).limitInterpretation

noncomputable abbrev compiledLimitRecords :=
  DemandInterpretation.limit (ScheduledLedger.rows O seed charts start)

variable {Γ : DemandScope.{m,m,m} J} {i d}

theorem eval_at_limit_to_new {env : Γ.Env (carrierChain O seed charts start).colimit}
    {term : DemandTerm R Γ i d} {value : ((carrierChain O seed charts start).colimit.carrier i).At d}
    (evaluation : DemandTerm.Eval (limitRecords O seed charts start) env term value) :
    DemandTerm.Eval (compiledLimitRecords O seed charts start) env
      (ScheduledLedger.newTerm O seed charts start term) value := by
  induction evaluation with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | call arguments row _ ih =>
    exact DemandTerm.Eval.call (records := compiledLimitRecords O seed charts start)
      (env := env) (fun slot => ScheduledLedger.newTerm O seed charts start (arguments slot)) row ih

theorem eval_at_limit_to_old {env : Γ.Env (carrierChain O seed charts start).colimit}
    {term : DemandTerm (ScheduledLedger.rows O seed charts start) Γ i d}
    {value : ((carrierChain O seed charts start).colimit.carrier i).At d}
    (evaluation : DemandTerm.Eval (compiledLimitRecords O seed charts start) env term value) :
    DemandTerm.Eval (limitRecords O seed charts start) env (ScheduledLedger.oldTerm O seed charts start term) value := by
  induction evaluation with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | call arguments row _ ih =>
    exact DemandTerm.Eval.call (records := limitRecords O seed charts start)
      (env := env) (fun slot => ScheduledLedger.oldTerm O seed charts start (arguments slot)) row ih

theorem holds_at_limit_to_new {env : Γ.Env (carrierChain O seed charts start).colimit} {test : DemandTest R Γ}
    (holds : test.Holds (limitRecords O seed charts start) env) :
    (ScheduledLedger.newTest O seed charts start test).Holds (compiledLimitRecords O seed charts start) env := by
  cases test with
  | defined term =>
    obtain ⟨value, evaluated⟩ := holds
    exact ⟨value, eval_at_limit_to_new O seed charts start evaluated⟩
  | equal left right =>
    obtain ⟨value, first, last⟩ := holds
    exact ⟨value, eval_at_limit_to_new O seed charts start first, eval_at_limit_to_new O seed charts start last⟩

theorem holds_at_limit_to_old {env : Γ.Env (carrierChain O seed charts start).colimit}
    {test : DemandTest (ScheduledLedger.rows O seed charts start) Γ}
    (holds : test.Holds (compiledLimitRecords O seed charts start) env) :
    (ScheduledLedger.oldTest O seed charts start test).Holds (limitRecords O seed charts start) env := by
  cases test with
  | defined term =>
    obtain ⟨value, evaluated⟩ := holds
    exact ⟨value, eval_at_limit_to_old O seed charts start evaluated⟩
  | equal left right =>
    obtain ⟨value, first, last⟩ := holds
    exact ⟨value, eval_at_limit_to_old O seed charts start first, eval_at_limit_to_old O seed charts start last⟩

/-- Under a uniform signature bound the actual source colimit is a full
    functional model of the positive tests, in the original profile. -/
theorem source_full (bound : ScheduledLedger.SignatureBound O seed start) :
    LedgerIteration.FullTarget (limitRecords O seed charts start) seed.live.templates where
  functional {_} first last same := ScheduledLedger.functional_limit O seed charts start bound first last same
  eligible {op} env witnessed := by
    have realized := (ScheduledLedger.exact_limit O seed charts start bound (op := op) env).mpr
      (fun check => holds_at_limit_to_new O seed charts start (witnessed check))
    obtain ⟨a, row, same⟩ := realized
    exact ⟨⟨a, row⟩, fun slot => congrFun same slot⟩
  reverse {op} tagged check := by
    have realized : (ScheduledLedger.rows O seed charts start).Realized (op := op)
        (fun slot => (limitRecords O seed charts start).input tagged slot) := ⟨tagged.1, tagged.2, rfl⟩
    have witnessed := (ScheduledLedger.exact_limit O seed charts start bound _).mp realized check
    have original := holds_at_limit_to_old O seed charts start witnessed
    exact ScheduledLedger.old_new_test O seed charts start (seed.live.templates.test op check) ▸ original

end SourceModel
end ScheduledTarget
end NatCubical.Glue.Sections.PrincipalMatching
