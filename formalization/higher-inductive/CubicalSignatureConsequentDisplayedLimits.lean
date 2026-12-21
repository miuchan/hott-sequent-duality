import CubicalSignatureSplitModelFibrations
import CubicalSignatureConsequentModelLimits

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLaws

open LedgerIteration ConstructorCharts ScheduledTarget

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {Index : Type m} {Edge : Index → Index → Type m}
  {written : Signature.Presentation sig} {seed : Diagram.{m,m,m} J}

/-- A diagram of displayed models over the same canonical base, with
    strict maps compatible with its projections and the given seed lifts. -/
structure DisplayedFamily (C : DiagramChain.{m,m,m,m} S J) (written : Signature.Presentation sig)
    (seed : Diagram.{m,m,m} J) (Edge : Index → Index → Type m) where
  rules : Index → Signature.Presentation.DisplayedRules C written seed
  edge : ∀ {a b}, Edge a b → DiagramMap (rules a).motive.total (rules b).motive.total
  rows : ∀ {a b} (arrow : Edge a b),
    DemandInterpretation.Map (rules a).methods.totalRows (rules b).methods.totalRows (edge arrow)
  over : ∀ {a b} (arrow : Edge a b), composeMap (edge arrow) (rules b).motive.projection = (rules a).motive.projection
  seeds : ∀ {a b} (arrow : Edge a b), composeMap (rules a).seedLift (edge arrow) = (rules b).seedLift

namespace DisplayedFamily

inductive AugmentedEdge (Edge : Index → Index → Type m) : Option Index → Option Index → Type m
  | projection (a : Index) : AugmentedEdge Edge (some a) none
  | component {a b} (arrow : Edge a b) : AugmentedEdge Edge (some a) (some b)

variable (display : DisplayedFamily C written seed Edge)

local notation "Canonical" => canonicalAt written C seed
local notation "CanonicalRows" => written.model C seed

private noncomputable def diagrams : DiagramFamily J (AugmentedEdge Edge) where
  vertex
    | none => Canonical
    | some a => (display.rules a).motive.total
  edge {_ _} arrow := by
    cases arrow with
    | projection a => exact (display.rules a).motive.projection
    | component arrow => exact display.edge arrow

private theorem base_full : FullTarget CanonicalRows (written.domains.templates C) :=
  let original := written.domains.seed C seed
  ((written.lower C).canonicalTheory original).canonical_full original

private noncomputable def models : DemandInterpretation.ModelFamily (sig.profile C) display.diagrams where
  vertex
    | none => CanonicalRows
    | some a => (display.rules a).methods.totalRows
  edge {_ _} arrow := by
    cases arrow with
    | projection a => exact (display.rules a).methods.projectRows
    | component arrow => exact display.rows arrow
  functional
    | none => base_full.functional
    | some a => (display.rules a).functional

private theorem models_full (a : Option Index) :
    FullTarget (display.models.vertex a) (written.domains.templates C) :=
  match a with
  | none => base_full
  | some a => (display.rules a).full

private theorem models_compute (typed : Typed (C := C) written) (a : Option Index) :
    written.RowsCompute (display.models.vertex a) :=
  match a with
  | none => canonical_computes written seed typed
  | some a => (display.rules a).equations

private noncomputable def seedCone : display.diagrams.Cone seed where
  leg
    | none => seedInclusion written C seed
    | some a => (display.rules a).seedLift
  commutes {_ _} arrow := by
    cases arrow with
    | projection a => exact DiagramMap.ext_components fun i _ point => (display.rules a).seedOver i _ point
    | component arrow => exact display.seeds arrow

private noncomputable abbrev p := display.diagrams.projection none
private noncomputable abbrev pRows := display.models.projection none

/-- Even for an empty family, the distinguished base vertex is present,
    so the resulting motive is a family over the original canonical base. -/
noncomputable def motive : SplitMotive Canonical := SplitMotive.ofMap display.p

noncomputable def methods : DisplayedMethods display.motive CanonicalRows :=
  DisplayedMethods.OfMap.methods display.pRows base_full.functional

theorem method_full : FullTarget display.methods.totalRows (written.domains.templates C) :=
  DisplayedMethods.OfMap.full display.pRows base_full.functional (display.models.full display.models_full)

theorem method_domains : written.domains.MethodDomains display.methods :=
  written.domains.method_domains_of_full display.methods
    (DisplayedMethods.OfMap.admission_extensional display.pRows base_full.functional) display.method_full

/-- The coherent family of full displayed models gives actual dependent
    methods and original laws after rebuilding their common fibres. -/
noncomputable def limit (typed : Typed (C := C) written) :
    Signature.Presentation.DisplayedRules C written seed where
  motive := display.motive
  methods := display.methods
  functional := display.method_full.functional
  domains := display.method_domains
  equations := written.rows_compute_in_fibres display.pRows base_full.functional
    (display.models.full display.models_full).functional
    (limit_computes written display.models (display.models_compute typed))
  seedLift := composeMap display.seedCone.lift (SplitMotive.pack display.p)
  seedOver _ _ _ := rfl

/-- A projection of the literal dependent limit to a component motive. -/
noncomputable def coordinate (a : Index) : DiagramMap display.motive.total (display.rules a).motive.total :=
  composeMap (SplitMotive.unpack display.p) (display.diagrams.projection (some a))

noncomputable def coordinateRows (a : Index) :
    DemandInterpretation.Map display.methods.totalRows (display.rules a).methods.totalRows (display.coordinate a) :=
  composeRows (DisplayedMethods.OfMap.unpackRows display.pRows base_full.functional) (display.models.projection (some a))

theorem coordinate_over_base (a : Index) :
    composeMap (display.coordinate a) (display.rules a).motive.projection = display.motive.projection :=
  DiagramMap.ext_components fun _ _ point =>
    (point.2.val.property (.projection a)).trans point.2.property

theorem coordinates_commute {a b} (arrow : Edge a b) :
    composeMap (display.coordinate a) (display.edge arrow) = display.coordinate b :=
  DiagramMap.ext_components fun _ _ point => point.2.val.property (.component arrow)

/-- A cone over a fixed base map in the category of structural diagrams. -/
structure Cone (W : Diagram.{m,m,m} J) where
  base : DiagramMap W Canonical
  leg : ∀ a, DiagramMap W (display.rules a).motive.total
  over : ∀ a, composeMap (leg a) (display.rules a).motive.projection = base
  commutes : ∀ {a b} (arrow : Edge a b), composeMap (leg a) (display.edge arrow) = leg b

namespace Cone

variable {display} {W : Diagram.{m,m,m} J} (cone : display.Cone W)

private noncomputable def diagrams : display.diagrams.Cone W where
  leg
    | none => cone.base
    | some a => cone.leg a
  commutes {_ _} arrow := by
    cases arrow with
    | projection a => exact cone.over a
    | component arrow => exact cone.commutes arrow

noncomputable def lift : DiagramMap W display.motive.total :=
  composeMap cone.diagrams.lift (SplitMotive.pack display.p)

theorem lift_base : composeMap cone.lift display.motive.projection = cone.base :=
  DiagramMap.ext_components fun _ _ _ => rfl

theorem lift_coordinate (a : Index) : composeMap cone.lift (display.coordinate a) = cone.leg a :=
  DiagramMap.ext_components fun _ _ _ => rfl

theorem lift_unique (other : DiagramMap W display.motive.total)
    (base : composeMap other display.motive.projection = cone.base)
    (legs : ∀ a, composeMap other (display.coordinate a) = cone.leg a) : other = cone.lift := by
  apply DiagramMap.ext_components
  intro i d point
  apply SplitMotive.unpack_injective display.p
  apply Subtype.ext
  funext index
  cases index with
  | none =>
    exact ((other.component i).apply point).2.property.trans
      (congrArg (fun f => (f.component i).apply point) base)
  | some a =>
    exact congrArg (fun f => (f.component i).apply point) (legs a)

/-- A cone with actual row maps gets an actual row-preserving lift. -/
noncomputable def liftRows {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) W}
    (baseRows : DemandInterpretation.Map records CanonicalRows cone.base)
    (legs : ∀ a, DemandInterpretation.Map records (display.rules a).methods.totalRows (cone.leg a)) :
    DemandInterpretation.Map records display.methods.totalRows cone.lift :=
  composeRows (display.models.liftRows cone.diagrams (fun index => match index with
    | none => baseRows
    | some a => legs a))
    (DisplayedMethods.OfMap.packRows display.pRows base_full.functional (display.models.full display.models_full).functional)

end Cone

/-- Guard truth in the dependent limit is exact at the base and at
    every component, including for arbitrary infinitary argument slots. -/
theorem guards_iff {scope : DemandScope.{m,m,m} J} (test : DemandTest (sig.profile C) scope)
    (env : scope.Env display.motive.total) :
    test.Holds display.methods.totalRows env ↔
      test.Holds CanonicalRows (env.map display.motive.projection) ∧
        ∀ a, test.Holds (display.rules a).methods.totalRows (env.map (display.coordinate a)) := by
  let rootEnv := env.map (SplitMotive.unpack display.p)
  have root : rootEnv.map display.p = env.map display.motive.projection :=
    funext fun name => (env name).2.property
  rw [← root]
  refine (DisplayedMethods.OfMap.holds_unpack_iff display.pRows base_full.functional
    (display.models.full display.models_full).functional test env).trans ((display.models.holds_iff test).trans ?_)
  exact ⟨fun each => ⟨each none, fun a => each (some a)⟩,
    fun ⟨base, each⟩ index => match index with | none => base | some a => each a⟩

variable (typed : Typed (C := C) written)

/-- The limiting dependent section projects to the actual dependent
    eliminator in each component. The given seed lifts commute strictly. -/
theorem elimination_projects (a : Index) :
    composeMap ((display.limit typed).eliminate typed).graph (display.coordinate a) =
      ((display.rules a).eliminate typed).graph := by
  let rule := display.rules a
  let sectionValue := (display.limit typed).eliminate typed
  let localSection := rule.eliminate typed
  have rowMap := composeRows
    (display.methods.graphRows ((display.limit typed).eliminate_computes typed)) (display.coordinateRows a)
  have seedCommutes :
      composeMap (seedInclusion written C seed) (composeMap sectionValue.graph (display.coordinate a)) = rule.seedLift := by
    change composeMap (composeMap (seedInclusion written C seed) sectionValue.graph) (display.coordinate a) = rule.seedLift
    rw [show composeMap (seedInclusion written C seed) sectionValue.graph = (display.limit typed).seedLift
      from (display.limit typed).eliminate_seed typed]
    exact DiagramMap.ext_components fun _ _ _ => rfl
  obtain ⟨_, _, _, unique⟩ := initial_over_original_seed written seed typed rule.methods.totalRows
    rule.full rule.equations rule.seedLift
  exact (unique _ rowMap seedCommutes).trans
    (unique localSection.graph (rule.methods.graphRows (rule.eliminate_computes typed))
      (rule.eliminate_seed typed)).symm

/-- The component eliminators are the legs of a strict cone over the
    identity, and their lift is the eliminator of the limit. -/
noncomputable def eliminationCone : display.Cone Canonical where
  base := DefinitionalInterpretation.identityDiagram _
  leg a := ((display.rules a).eliminate typed).graph
  over a := by
    rw [← display.elimination_projects typed a]
    change composeMap ((display.limit typed).eliminate typed).graph
      (composeMap (display.coordinate a) (display.rules a).motive.projection) = _
    exact (congrArg (composeMap ((display.limit typed).eliminate typed).graph) (display.coordinate_over_base a)).trans
      (DiagramMap.ext_components fun _ _ _ => rfl)
  commutes {_ _} arrow := by
    rw [← display.elimination_projects typed _, ← display.elimination_projects typed _]
    change composeMap ((display.limit typed).eliminate typed).graph
      (composeMap (display.coordinate _) (display.edge arrow)) = _
    exact congrArg (composeMap ((display.limit typed).eliminate typed).graph) (display.coordinates_commute arrow)

theorem elimination_is_lift :
    ((display.limit typed).eliminate typed).graph = (display.eliminationCone typed).lift :=
  (display.eliminationCone typed).lift_unique _ (DiagramMap.ext_components fun _ _ _ => rfl)
    (display.elimination_projects typed)

/-- The eliminated source expression computes after replacing the
    entire argument table. The projected output is the observation of
    the actual projected row in that component. -/
theorem projected_written_law (a : Index) {i d} (law : written.Law i d)
    (row : (CanonicalRows).Row (written.equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env Canonical)
    (entries : Signature.Code.Substitution sig (sig.head (written.equation law).op).inputs.scope scope)
    (read : ∀ slot, DemandTerm.Eval CanonicalRows env ((entries slot).lower C) ((CanonicalRows).input row slot)) :
    let eq := written.equation law
    let toLimit := display.methods.graphRows ((display.limit typed).eliminate_computes typed)
    let toCoordinate := display.coordinateRows a
    DemandTerm.Eval (display.rules a).methods.totalRows (env.map ((display.rules a).eliminate typed).graph)
      ((eq.result.substitute entries).lower C) ((eq.lower C).observe
        ((display.rules a).methods.totalRows.output (toCoordinate.row (toLimit.row row)))) := by
  let eq := written.equation law
  let toLimit := display.methods.graphRows ((display.limit typed).eliminate_computes typed)
  let toCoordinate := display.coordinateRows a
  have evaluated := ((display.limit typed).eliminate_written_law typed law row env entries read).map toCoordinate
  have environment : (env.map ((display.limit typed).eliminate typed).graph).map (display.coordinate a) =
      env.map ((display.rules a).eliminate typed).graph :=
    congrArg (fun map => env.map map) (display.elimination_projects typed a)
  have observed : (eq.lower C).observe ((display.rules a).methods.totalRows.output
      (toCoordinate.row (toLimit.row row))) =
      ((display.coordinate a).component i).apply ((eq.lower C).observe (display.methods.totalRows.output (toLimit.row row))) :=
    (congrArg (eq.lower C).observe (toCoordinate.output (toLimit.row row))).trans
      ((eq.lower C).observe_map (display.coordinate a) (display.methods.totalRows.output (toLimit.row row)))
  change DemandTerm.Eval (display.rules a).methods.totalRows (env.map ((display.rules a).eliminate typed).graph)
    ((eq.result.substitute entries).lower C) ((eq.lower C).observe
      ((display.rules a).methods.totalRows.output (toCoordinate.row (toLimit.row row))))
  rw [observed, ← environment]
  exact evaluated

end DisplayedFamily

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentLaws
