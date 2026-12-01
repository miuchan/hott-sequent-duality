import CubicalSignatureModelPullbacks

namespace NatCubical.Glue.Sections.PrincipalMatching

open LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {Index : Type m} {Edge : Index → Index → Type m}

/-- A small diagram of cubical structural diagrams, presented by its
    vertices and arrows. Every small category diagram gives such data. -/
structure DiagramFamily (J : SortCategory.{m,m}) (Edge : Index → Index → Type m) where
  vertex : Index → Diagram.{m,m,m} J
  edge : ∀ {a b}, Edge a b → DiagramMap (vertex a) (vertex b)

namespace DiagramFamily

variable (family : DiagramFamily J Edge)

/-- The empty arrow family makes the limit an arbitrary indexed product. -/
def discrete (vertices : Index → Diagram.{m,m,m} J) :
    DiagramFamily J (fun (_ _ : Index) => PEmpty) where
  vertex := vertices
  edge arrow := arrow.elim

def At (i : J.Obj) (d : Nat) :=
  { value : ∀ a, ((family.vertex a).carrier i).At d //
    ∀ {a b} (arrow : Edge a b), ((family.edge arrow).component i).apply (value a) = value b }

def presheaf (i : J.Obj) : Presheaf.{m} where
  At := family.At i
  restrict value sub := ⟨fun a => ((family.vertex a).carrier i).restrict (value.val a) sub, fun arrow =>
    (((family.edge arrow).component i).natural _ sub).symm.trans
      (congrArg (fun point => ((family.vertex _).carrier i).restrict point sub) (value.property arrow))⟩
  identity value := Subtype.ext (funext fun a => ((family.vertex a).carrier i).identity (value.val a))
  compose value first next := Subtype.ext (funext fun a =>
    ((family.vertex a).carrier i).compose (value.val a) first next)
  congruent := by
    intro d e value first next equal
    exact Subtype.ext (funext fun a => ((family.vertex a).carrier i).congruent (value.val a) equal)

def limit : Diagram.{m,m,m} J where
  carrier := family.presheaf
  arrow arrow := {
    apply value := ⟨fun a => ((family.vertex a).arrow arrow).apply (value.val a), fun edge =>
      ((family.edge edge).commutes arrow _).symm.trans
        (congrArg ((family.vertex _).arrow arrow).apply (value.property edge))⟩
    natural value sub := Subtype.ext (funext fun a => ((family.vertex a).arrow arrow).natural (value.val a) sub) }
  identity value := Subtype.ext (funext fun a => (family.vertex a).identity (value.val a))
  compose first next value := Subtype.ext (funext fun a => (family.vertex a).compose first next (value.val a))

def projection (a : Index) : DiagramMap family.limit (family.vertex a) where
  component _ := ⟨fun value => value.val a, fun _ _ => rfl⟩
  commutes _ _ := rfl

theorem projection_commutes {a b : Index} (arrow : Edge a b) :
    composeMap (family.projection a) (family.edge arrow) = family.projection b :=
  DiagramMap.ext_components fun _ _ value => value.property arrow

structure Cone (W : Diagram.{m,m,m} J) where
  leg : ∀ a, DiagramMap W (family.vertex a)
  commutes : ∀ {a b} (arrow : Edge a b), composeMap (leg a) (family.edge arrow) = leg b

namespace Cone

variable {family} {W : Diagram.{m,m,m} J} (cone : family.Cone W)

def lift : DiagramMap W family.limit where
  component i := {
    apply point := ⟨fun a => ((cone.leg a).component i).apply point, fun arrow =>
      congrArg (fun map => (map.component i).apply point) (cone.commutes arrow)⟩
    natural point sub := Subtype.ext (funext fun a => ((cone.leg a).component i).natural point sub) }
  commutes arrow point := Subtype.ext (funext fun a => (cone.leg a).commutes arrow point)

theorem lift_projection (a : Index) : composeMap cone.lift (family.projection a) = cone.leg a :=
  DiagramMap.ext_components fun _ _ _ => rfl

theorem lift_unique (other : DiagramMap W family.limit)
    (projects : ∀ a, composeMap other (family.projection a) = cone.leg a) :
    other = cone.lift :=
  DiagramMap.ext_components fun i _ point => Subtype.ext (funext fun a =>
    congrArg (fun map => (map.component i).apply point) (projects a))

end Cone

end DiagramFamily

namespace DemandInterpretation

/-- Every arrow carries actual rows. Functionality in each component
    determines the output of a compatible family of rows. -/
structure ModelFamily (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) (family : DiagramFamily J Edge) where
  vertex : ∀ a, DemandInterpretation.{m,m,m,m,m,m,m,m,m} R (family.vertex a)
  edge : ∀ {a b} (arrow : Edge a b), DemandInterpretation.Map (vertex a) (vertex b) (family.edge arrow)
  functional : ∀ a, TargetEvaluation.Functional (vertex a)

namespace ModelFamily

variable {family : DiagramFamily J Edge} (models : ModelFamily R family)

def discrete {vertices : Index → Diagram.{m,m,m} J}
    (records : ∀ a, DemandInterpretation.{m,m,m,m,m,m,m,m,m} R (vertices a))
    (functional : ∀ a, TargetEvaluation.Functional (records a)) :
    ModelFamily R (DiagramFamily.discrete vertices) where
  vertex := records
  edge arrow := arrow.elim
  functional := functional

structure Row (op : R.Operation) where
  entry : ∀ a, (models.vertex a).Row op
  inputs_commute : ∀ {a b} (arrow : Edge a b) slot,
    ((family.edge arrow).component (R.inputSort op slot)).apply ((models.vertex a).input (entry a) slot) =
      (models.vertex b).input (entry b) slot

theorem output_commutes {op} (row : models.Row op) {a b} (arrow : Edge a b) :
    ((family.edge arrow).component (R.outputSort op)).apply ((models.vertex a).output (row.entry a)) =
      (models.vertex b).output (row.entry b) :=
  ((models.edge arrow).output (row.entry a)).symm.trans
    (models.functional b ((models.edge arrow).row (row.entry a)) (row.entry b)
      (fun slot => ((models.edge arrow).input (row.entry a) slot).trans (row.inputs_commute arrow slot)))

def limit : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R family.limit where
  Row := models.Row
  input row slot := ⟨fun a => (models.vertex a).input (row.entry a) slot, fun arrow => row.inputs_commute arrow slot⟩
  output row := ⟨fun a => (models.vertex a).output (row.entry a), fun arrow => models.output_commutes row arrow⟩

def projection (a : Index) : DemandInterpretation.Map models.limit (models.vertex a) (family.projection a) where
  row row := row.entry a
  input _ _ := rfl
  output _ := rfl

variable {W : Diagram.{m,m,m} J} {w : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R W}

def liftRows (cone : family.Cone W) (legs : ∀ a, DemandInterpretation.Map w (models.vertex a) (cone.leg a)) :
    DemandInterpretation.Map w models.limit cone.lift where
  row row := ⟨fun a => (legs a).row row, fun {a b} arrow slot => by
    rw [(legs a).input row slot, (legs b).input row slot]
    exact congrArg (fun map => (map.component _).apply (w.input row slot)) (cone.commutes arrow)⟩
  input row slot := Subtype.ext (funext fun a => (legs a).input row slot)
  output row := Subtype.ext (funext fun a => (legs a).output row)

section Evaluation

variable {scope : DemandScope.{m,m,m} J} {env : scope.Env family.limit}

theorem evaluation_commutes {i d} (term : DemandTerm R scope i d)
    {values : ∀ a, ((family.vertex a).carrier i).At d}
    (evaluations : ∀ a, DemandTerm.Eval (models.vertex a) (env.map (family.projection a)) term (values a))
    {a b} (arrow : Edge a b) :
    ((family.edge arrow).component i).apply (values a) = values b := by
  have moved := (evaluations a).map (models.edge arrow)
  have environments : (env.map (family.projection a)).map (family.edge arrow) =
      env.map (family.projection b) :=
    funext fun name => (env name).property arrow
  rw [environments] at moved
  exact TargetEvaluation.unique (models.vertex b) _ (models.functional b) term moved (evaluations b)

private theorem change_evaluation_result {i d} {term : DemandTerm R scope i d}
    {first second : (family.limit.carrier i).At d}
    (evaluates : DemandTerm.Eval models.limit env term first) (equal : first.val = second.val) :
    DemandTerm.Eval models.limit env term second :=
  (Subtype.ext equal) ▸ evaluates

private theorem pack_evaluation {i d} (term : DemandTerm R scope i d)
    {values : ∀ a, ((family.vertex a).carrier i).At d}
    (evaluations : ∀ a, DemandTerm.Eval (models.vertex a) (env.map (family.projection a)) term (values a)) :
    ∃ coherent : ∀ {a b} (arrow : Edge a b), ((family.edge arrow).component i).apply (values a) = values b,
      DemandTerm.Eval models.limit env term ⟨values, coherent⟩ := by
  induction term with
  | var name =>
    have same := funext fun a => TargetEvaluation.inspect (models.vertex a) _ (evaluations a)
    subst values
    exact ⟨fun arrow => (env name).property arrow, .var name⟩
  | restrict sub term ih =>
    have inspected := fun a => TargetEvaluation.inspect (models.vertex a) _ (evaluations a)
    let child := fun a => Classical.choose (inspected a)
    have proof := fun a => (Classical.choose_spec (inspected a)).1
    obtain ⟨agrees, evaluated⟩ := ih proof
    have equal : (fun a => ((family.vertex a).carrier _).restrict (child a) sub) = values :=
      funext fun a => (Classical.choose_spec (inspected a)).2
    exact ⟨fun arrow => models.evaluation_commutes (.restrict sub term) evaluations arrow,
      models.change_evaluation_result (DemandTerm.Eval.restrict sub evaluated) equal⟩
  | project arrow term ih =>
    have inspected := fun a => TargetEvaluation.inspect (models.vertex a) _ (evaluations a)
    let child := fun a => Classical.choose (inspected a)
    have proof := fun a => (Classical.choose_spec (inspected a)).1
    obtain ⟨agrees, evaluated⟩ := ih proof
    have equal : (fun a => ((family.vertex a).arrow arrow).apply (child a)) = values :=
      funext fun a => (Classical.choose_spec (inspected a)).2
    exact ⟨fun edge => models.evaluation_commutes (.project arrow term) evaluations edge,
      models.change_evaluation_result (DemandTerm.Eval.project arrow evaluated) equal⟩
  | call op terms ih =>
    have inspected := fun a => TargetEvaluation.inspect (models.vertex a) _ (evaluations a)
    let entries := fun a => Classical.choose (inspected a)
    have arguments := fun a => (Classical.choose_spec (inspected a)).1
    let row : models.Row op := ⟨entries, fun arrow slot =>
      models.evaluation_commutes (terms slot) (fun a => arguments a slot) arrow⟩
    have computed : DemandTerm.Eval models.limit env (.call op terms) (models.limit.output row) :=
      DemandTerm.Eval.call (records := models.limit) (env := env) terms row fun slot => (ih slot (fun a => arguments a slot)).elim fun _ found => found
    have equal : (models.limit.output row).val = values :=
      funext fun a => (Classical.choose_spec (inspected a)).2
    exact ⟨fun arrow => models.evaluation_commutes (.call op terms) evaluations arrow, models.change_evaluation_result computed equal⟩

/-- Evaluation of actual well-founded positive terms is detected by
    all projections, including when each constructor has infinitely many slots. -/
theorem eval_iff {i d} (term : DemandTerm R scope i d) (result : (family.limit.carrier i).At d) :
    DemandTerm.Eval models.limit env term result ↔
      ∀ a, DemandTerm.Eval (models.vertex a) (env.map (family.projection a)) term (result.val a) := by
  constructor
  · exact fun eval a => eval.map (models.projection a)
  · exact fun all => (models.pack_evaluation term all).elim fun _ eval => eval

theorem holds_iff (test : DemandTest R scope) :
    test.Holds models.limit env ↔ ∀ a, test.Holds (models.vertex a) (env.map (family.projection a)) := by
  constructor
  · exact fun holds a => DemandTest.holds_map (models.projection a) holds
  · intro holds
    cases test with
    | defined term =>
      have found := fun a => Classical.choose_spec (holds a)
      obtain ⟨_, evaluated⟩ := models.pack_evaluation term found
      exact ⟨_, evaluated⟩
    | equal first second =>
      have found := fun a => Classical.choose_spec (holds a)
      obtain ⟨_, evaluated⟩ := models.pack_evaluation first (fun a => (found a).1)
      exact ⟨_, evaluated, (models.eval_iff second _).mpr fun a => (found a).2⟩

end Evaluation

theorem full {templates} (each : ∀ a, FullTarget (models.vertex a) templates) :
    FullTarget models.limit templates where
  functional row next same := Subtype.ext (funext fun a =>
    (each a).functional (row.entry a) (next.entry a)
      (fun slot => congrArg (fun point => point.val a) (same slot)))
  eligible {op} env guards := by
    have eligible := fun a => (each a).eligible (env.map (family.projection a))
      (fun guard => (models.holds_iff _).mp (guards guard) a)
    let entries := fun a => Classical.choose (eligible a)
    have inputs := fun a => Classical.choose_spec (eligible a)
    let row : models.Row op := ⟨entries, fun {a b} arrow slot =>
      (congrArg ((family.edge arrow).component _).apply (inputs a slot)).trans
        (((env slot).property arrow).trans (inputs b slot).symm)⟩
    exact ⟨row, fun slot => Subtype.ext (funext fun a => inputs a slot)⟩
  reverse row guard := (models.holds_iff _).mpr fun a => (each a).reverse (row.entry a) guard

end ModelFamily

end DemandInterpretation

end NatCubical.Glue.Sections.PrincipalMatching
