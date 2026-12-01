import CubicalSignatureConsequentDisplayedLimits
import CubicalSignatureSymmetricGuards
import CubicalSignatureVaryingInfinitary

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentDisplayedLimitExample

open LedgerIteration ConstructorCharts ScheduledTarget
open Signature

private def swapped :
    (sig : Signature UnboundedProfile.sorts) ×
      (written : Presentation sig) × PLift (ConsequentLaws.Typed (C := UnboundedProfile.chain) written) :=
  ⟨_, _, ⟨SymmetricGuards.Examples.consequent_typed⟩⟩

private abbrev sig := swapped.1
private abbrev written := swapped.2.1
private abbrev chain := UnboundedProfile.chain
private abbrev profile := sig.profile chain
private abbrev labels := SignatureVaryingInfinitary.naturalDiagram UnboundedProfile.sorts

private def labelRows : DemandInterpretation profile labels where
  Row _ := Nat
  input row _ := row
  output row := row

private theorem root_cases (root : Fin 2) :
    root = (⟨0, by decide⟩ : Fin 2) ∨ root = (⟨1, by decide⟩ : Fin 2) := by
  have bound := root.isLt
  by_cases first : root.val = 0
  · exact Or.inl (Fin.ext first)
  · exact Or.inr (Fin.ext (show root.val = 1 by omega))

private theorem slot_exists (op : profile.Operation) : Nonempty (profile.Slot op) := by
  rcases op with ⟨⟨root⟩, tag⟩
  rcases root_cases root with rfl | rfl <;> exact ⟨Sum.inr PUnit.unit⟩

private theorem label_functional : TargetEvaluation.Functional labelRows := by
  intro op left right same
  obtain ⟨slot⟩ := slot_exists op
  exact same slot

private theorem term_stays_label {scope : DemandScope UnboundedProfile.sorts} {env : scope.Env labels}
    {n : Nat} (all : ∀ slot, env slot = n) {i d} {term : DemandTerm profile scope i d}
    {value : (labels.carrier i).At d} (eval : DemandTerm.Eval labelRows env term value) : value = n := by
  induction eval with
  | var slot => exact all slot
  | restrict _ _ child => exact child
  | project _ _ child => exact child
  | @call op _ _ _ args =>
    obtain ⟨slot⟩ := slot_exists op
    exact args slot

private theorem label_guard (records : DemandInterpretation profile labels) {op : profile.Operation} (n : Nat) (guard : (written.domains.templates chain).Index op) :
    ((written.domains.templates chain).test op guard).Holds records (fun _ => n) := by
  rcases op with ⟨⟨root⟩, tag⟩
  rcases root_cases root with rfl | rfl
  all_goals
    cases guard with
    | inl old =>
      cases old with
      | inl impossible => cases impossible
      | inr impossible => cases impossible.property
    | inr actual =>
      rcases actual with ⟨name, evidence⟩
      cases name
      let scope : DemandScope UnboundedProfile.sorts :=
        (Arity.small (Arity.small (Arity.empty) () 0) () 0).scope
      let lastName : scope.Variable := Sum.inr PUnit.unit
      let priorName : scope.Variable := Sum.inl (Sum.inr PUnit.unit)
      let leftTerm : DemandTerm profile scope () 0 :=
        .project () (.restrict BoundSides.CubeSub.identity (DemandTerm.var (scope := scope) lastName))
      let rightTerm : DemandTerm profile scope () 0 :=
        .project () (.restrict BoundSides.CubeSub.identity (DemandTerm.var (scope := scope) priorName))
      change (DemandTest.equal leftTerm rightTerm).Holds records (fun _ => n)
      exact ⟨n, .project () (.restrict BoundSides.CubeSub.identity (.var lastName)),
        .project () (.restrict BoundSides.CubeSub.identity (.var priorName))⟩

private theorem read_equality {scope : DemandScope.{0,0,0} UnboundedProfile.sorts} (env : scope.Env labels) {i d}
    (first second : DemandTerm profile scope i d)
    (a b : (labels.carrier i).At d) (left : DemandTerm.Eval labelRows env first a)
    (right : DemandTerm.Eval labelRows env second b) (guard : (DemandTest.equal first second).Holds labelRows env) :
    a = b := by
  obtain ⟨value, readsA, readsB⟩ := guard
  exact (TargetEvaluation.unique labelRows env label_functional first left readsA).trans
    (TargetEvaluation.unique labelRows env label_functional second readsB right)

private theorem label_eligible {op : profile.Operation} (env : (profile.scopeOf op).Env labels)
    (guards : ∀ guard, ((written.domains.templates chain).test op guard).Holds labelRows env) :
    ∃ row : labelRows.Row op, ∀ slot, labelRows.input row slot = env slot := by
  rcases op with ⟨⟨root⟩, tag⟩
  rcases root_cases root with rfl | rfl
  all_goals
    let scope : DemandScope UnboundedProfile.sorts :=
      (Arity.small (Arity.small Arity.empty () 0) () 0).scope
    let lastName : scope.Variable := Sum.inr PUnit.unit
    let priorName : scope.Variable := Sum.inl (Sum.inr PUnit.unit)
    let leftTerm : DemandTerm profile scope () 0 :=
      .project () (.restrict BoundSides.CubeSub.identity (DemandTerm.var (scope := scope) lastName))
    let rightTerm : DemandTerm profile scope () 0 :=
      .project () (.restrict BoundSides.CubeSub.identity (DemandTerm.var (scope := scope) priorName))
    have guard : (DemandTest.equal leftTerm rightTerm).Holds labelRows env :=
      guards (Sum.inr ⟨PUnit.unit, rfl⟩)
    have equal : env lastName = env priorName :=
      read_equality env leftTerm rightTerm _ _
        (.project () (.restrict BoundSides.CubeSub.identity (.var lastName)))
        (.project () (.restrict BoundSides.CubeSub.identity (.var priorName))) guard
    refine ⟨env priorName, ?_⟩
    intro slot
    rcases slot with (prior | last)
    · rcases prior with (empty | first)
      · exact empty.elim
      · cases first
        rfl
    · cases last
      exact equal.symm

private theorem label_full : FullTarget labelRows (written.domains.templates chain) where
  functional := label_functional
  eligible env guards := label_eligible env guards
  reverse row guard := label_guard labelRows row guard

private theorem label_laws : written.RowsCompute labelRows := by
  intro i d law
  dsimp only
  intro row
  obtain ⟨value, evaluated⟩ := ConsequentLaws.right_defined written labelRows label_full swapped.2.2.down law
    (fun slot => labelRows.input row slot) (label_full.reverse row)
  have same := term_stays_label (fun _ => rfl) evaluated
  exact same ▸ evaluated

private abbrev seed := written.domains.seed chain labels
private noncomputable abbrev theory := (written.lower chain).canonicalTheory seed
private noncomputable abbrev canonical := ConsequentLaws.canonicalAt written chain labels
private noncomputable abbrev inclusion := ConsequentLaws.seedInclusion written chain labels

private theorem canonical_full : FullTarget (written.model chain labels) (written.domains.templates chain) :=
  theory.canonical_full seed

private theorem canonical_computes : written.RowsCompute (written.model chain labels) :=
  ConsequentLaws.canonical_computes written labels swapped.2.2.down

private noncomputable def product : DiagramFamily UnboundedProfile.sorts (fun (_ _ : Bool) => PEmpty) :=
  DiagramFamily.discrete fun
    | false => canonical
    | true => labels

private noncomputable def productModels : DemandInterpretation.ModelFamily profile product where
  vertex
    | false => written.model chain labels
    | true => labelRows
  edge {_ _} impossible := impossible.elim
  functional
    | false => canonical_full.functional
    | true => label_functional

private theorem product_full : FullTarget productModels.limit (written.domains.templates chain) :=
  productModels.full fun
    | false => canonical_full
    | true => label_full

private theorem product_laws : written.RowsCompute productModels.limit :=
  ConsequentLaws.limit_computes written productModels fun
    | false => canonical_computes
    | true => label_laws

private noncomputable abbrev baseProjection := product.projection false
private noncomputable abbrev baseRows := productModels.projection false
private noncomputable abbrev motive := SplitMotive.ofMap baseProjection
private noncomputable abbrev methods := DisplayedMethods.OfMap.methods baseRows canonical_full.functional

private theorem packed_full : FullTarget methods.totalRows (written.domains.templates chain) :=
  DisplayedMethods.OfMap.full baseRows canonical_full.functional product_full

private noncomputable def pairCone {W : Diagram UnboundedProfile.sorts}
    (base : DiagramMap W canonical) (label : DiagramMap W labels) : product.Cone W where
  leg
    | false => base
    | true => label
  commutes {_ _} impossible := impossible.elim

private noncomputable def pair {W : Diagram UnboundedProfile.sorts}
    (base : DiagramMap W canonical) (label : DiagramMap W labels) : DiagramMap W motive.total :=
  composeMap (pairCone base label).lift (SplitMotive.pack baseProjection)

private def constantLabel {W : Diagram UnboundedProfile.sorts} (label : Nat) : DiagramMap W labels where
  component _ := ⟨fun _ => label, fun _ _ => rfl⟩
  commutes _ _ := rfl

private noncomputable def rule (colour : Nat) : written.DisplayedRules chain labels where
  motive := motive
  methods := methods
  functional := packed_full.functional
  domains := written.domains.method_domains_of_full methods
    (DisplayedMethods.OfMap.admission_extensional baseRows canonical_full.functional) packed_full
  equations := written.rows_compute_in_fibres baseRows canonical_full.functional product_full.functional product_laws
  seedLift := pair inclusion (constantLabel colour)
  seedOver _ _ _ := rfl

private def labelMap (f : Nat → Nat) : DiagramMap labels labels where
  component _ := ⟨fun value => f value, fun _ _ => rfl⟩
  commutes _ _ := rfl

private def labelMapRows (f : Nat → Nat) : DemandInterpretation.Map labelRows labelRows (labelMap f) where
  row := f
  input _ _ := rfl
  output _ := rfl

private noncomputable abbrev reassignCone (f : Nat → Nat) :=
  pairCone baseProjection (composeMap (product.projection true) (labelMap f))

private noncomputable def reassign (f : Nat → Nat) : DiagramMap motive.total motive.total :=
  composeMap (SplitMotive.unpack baseProjection)
    (pair baseProjection (composeMap (product.projection true) (labelMap f)))

private noncomputable def reassignRows (f : Nat → Nat) :
    DemandInterpretation.Map methods.totalRows methods.totalRows (reassign f) :=
  composeRows (DisplayedMethods.OfMap.unpackRows baseRows canonical_full.functional)
    (composeRows (productModels.liftRows (reassignCone f) (fun
      | false => baseRows
      | true => composeRows (productModels.projection true) (labelMapRows f)))
      (DisplayedMethods.OfMap.packRows baseRows canonical_full.functional product_full.functional))

private def nextValue (n value : Nat) : Nat := value * value + (n + 1)

private def iterate (initial : Nat) : Nat → Nat
  | 0 => initial
  | n+1 => nextValue n (iterate initial n)

inductive Step : Nat → Nat → Type
  | next (n : Nat) : Step n (n+1)

private noncomputable def tower : ConsequentLaws.DisplayedFamily chain written labels Step where
  rules n := rule (iterate 2 n)
  edge {a _} _ := reassign (nextValue a)
  rows {a _} _ := reassignRows (nextValue a)
  over _ := DiagramMap.ext_components fun _ _ point => point.2.property
  seeds {_ _} arrow := by
    cases arrow
    apply DiagramMap.ext_components
    intro i d point
    apply SplitMotive.unpack_injective baseProjection
    apply Subtype.ext
    funext coordinate
    cases coordinate <;> rfl

private noncomputable def labelReading : DiagramMap motive.total labels :=
  composeMap (SplitMotive.unpack baseProjection) (product.projection true)

private noncomputable def arbitraryColourCone (start : Nat) : tower.Cone canonical where
  base := DefinitionalInterpretation.identityDiagram _
  leg n := pair (DefinitionalInterpretation.identityDiagram _) (constantLabel (iterate start n))
  over _ := DiagramMap.ext_components fun _ _ _ => rfl
  commutes {_ _} arrow := by
    cases arrow
    apply DiagramMap.ext_components
    intro i d point
    apply SplitMotive.unpack_injective baseProjection
    apply Subtype.ext
    funext coordinate
    cases coordinate <;> rfl

/-- The coherent displayed fibre has at least two distinct elements
    at every point of the canonical base. -/
theorem limit_fibres_distinct {i d} (point : (canonical.carrier i).At d) :
    ∃ first next : (tower.motive.family i).fibre point, first ≠ next := by
  let first := (((arbitraryColourCone 0).lift).component i).apply point
  let next := (((arbitraryColourCone 1).lift).component i).apply point
  refine ⟨first.2, next.2, ?_⟩
  intro equal
  have paired : first = next := Sigma.ext rfl (heq_of_eq equal)
  have labelsEqual := congrArg (fun value =>
    (labelReading.component i).apply ((tower.coordinate 0).component i |>.apply value)) paired
  change (0 : Nat) = 1 at labelsEqual
  omega

private theorem colour_at_three_at {i : UnboundedProfile.sorts.Obj} {d : Nat} (label : Nat) :
    (labelReading.component i).apply (((tower.coordinate 3).component i).apply
      ((((tower.limit swapped.2.2.down).eliminate swapped.2.2.down).graph.component i).apply
        ((inclusion.component i).apply (d := d) label))) = (732 : Nat) := by
  have seedLaw := (tower.limit swapped.2.2.down).eliminate_seed swapped.2.2.down
  exact congrArg (fun f : DiagramMap labels tower.motive.total =>
    (labelReading.component i).apply (((tower.coordinate 3).component i).apply ((f.component i).apply (d := d) label)))
      seedLaw

/-- The actual limit eliminator reads 732 at coordinate 3 in the
    non-singleton family over every label from the original seed. -/
theorem colour_at_three (label : Nat) :
    (labelReading.component ()).apply (((tower.coordinate 3).component ()).apply
      ((((tower.limit swapped.2.2.down).eliminate swapped.2.2.down).graph.component ()).apply
        ((inclusion.component ()).apply (d := 0) label))) = (732 : Nat) :=
  colour_at_three_at (i := ()) (d := 0) label

private abbrev endpoint (side : Bool) := Presentation.Law.endpoint (written := written) (show PUnit from PUnit.unit) side
private abbrev endpointOp := (written.equation (endpoint false)).op

private theorem diagonal_row_exists :
    ∃ row : (written.model chain labels).Row endpointOp,
      ∀ slot, (written.model chain labels).input row slot =
        ((inclusion.component (profile.inputSort endpointOp slot)).apply (2 : Nat)) :=
  canonical_full.eligible (DemandScope.Env.map inclusion (fun _ => (2 : Nat) : (profile.scopeOf endpointOp).Env labels))
    (fun guard => DemandTest.holds_map (theory.canonicalSeed seed).rows (label_guard seed.live.records 2 guard))

private noncomputable def diagonalRow := Classical.choose diagonal_row_exists

private theorem identity_substitution {scope : DemandScope.{0,0,0} UnboundedProfile.sorts}
    {i d} (code : Code sig scope i d) :
    code.substitute (fun slot => Code.var slot) = code := by
  induction code with
  | var _ => rfl
  | restrict sub _ ih => exact congrArg (Code.restrict sub) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op entries ih => exact congrArg (Code.apply op) (funext ih)

/-- Both original endpoint expressions compute at the actual projected
    rows of a distinguished constructor in every non-singleton component. -/
theorem projected_raw_endpoints (n : Nat) (side : Bool) :
    let equation := written.equation (endpoint side)
    let limit := tower.limit swapped.2.2.down
    let combined := limit.methods.graphRows (limit.eliminate_computes swapped.2.2.down)
    let projected := tower.coordinateRows n
    DemandTerm.Eval (tower.rules n).methods.totalRows
      (DemandScope.Env.map ((tower.rules n).eliminate swapped.2.2.down).graph
        (fun slot => (written.model chain labels).input diagonalRow slot : (sig.head equation.op).inputs.scope.Env canonical))
      (equation.result.lower chain)
      ((equation.lower chain).observe ((tower.rules n).methods.totalRows.output
        (projected.row (combined.row diagonalRow)))) := by
  let equation := written.equation (endpoint side)
  let env : (sig.head equation.op).inputs.scope.Env canonical := fun slot => (written.model chain labels).input diagonalRow slot
  have computes := tower.projected_written_law swapped.2.2.down n (endpoint side) diagonalRow env
    (fun slot => Code.var slot) (fun slot => .var slot)
  dsimp only at computes ⊢
  rw [identity_substitution] at computes
  exact computes

private noncomputable def labelReadingRows :
    DemandInterpretation.Map methods.totalRows labelRows labelReading :=
  composeRows (DisplayedMethods.OfMap.unpackRows baseRows canonical_full.functional) (productModels.projection true)

/-- The distinguished projected constructor row has colour 732 at stage three. -/
theorem projected_constructor_label :
    let combined := tower.methods.graphRows ((tower.limit swapped.2.2.down).eliminate_computes swapped.2.2.down)
    let projected := tower.coordinateRows 3
    labelRows.output (labelReadingRows.row (projected.row (combined.row diagonalRow))) = (732 : Nat) := by
  let combined := tower.methods.graphRows ((tower.limit swapped.2.2.down).eliminate_computes swapped.2.2.down)
  let project := tower.coordinateRows 3
  let projected := composeRows (composeRows combined project) labelReadingRows
  obtain ⟨slot⟩ := slot_exists endpointOp
  change labelRows.input (projected.row diagonalRow) slot = (732 : Nat)
  have actual := Classical.choose_spec diagonal_row_exists slot
  let send := composeMap
    (composeMap ((tower.limit swapped.2.2.down).eliminate swapped.2.2.down).graph (tower.coordinate 3)) labelReading
  exact (projected.input diagonalRow slot).trans
    ((congrArg (send.component (profile.inputSort endpointOp slot)).apply actual).trans (colour_at_three_at 2))

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConsequentDisplayedLimitExample
