import CubicalSignaturePrintedUnionColimit

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedFiniteCarrier

open LedgerIteration Signature ConstructorCharts ScheduledTarget

open OrderedUnion
open PrintedUnion (catalogue written realized bornOperation)
open PrintedUnionColimit (prefixes carriers)
open FiniteRawScope AppendConstruction

universe m

section FiniteSupports

variable {K : SortCategory.{m,m}} (points : DiagramChain.{m,m,m,0} DirectedStages.natural K)
  {I : Type m} (layout : ConstructorOperands.Layout I)
  (sort : I → K.Obj) (degree : I → Nat)

include layout in
/-- Filtered quotient witnesses can be synchronized at or above a
    prescribed prefix for a finite typed table of actual cube values. -/
theorem lift_layout (minimum : Nat)
    (values : ∀ slot, (points.colimit.carrier (sort slot)).At (degree slot)) :
    ∃ n : Nat, minimum ≤ n ∧
      ∃ inputs : ∀ slot, ((points.stage n).carrier (sort slot)).At (degree slot),
        ∀ slot, ((points.inclusion n).component (sort slot)).apply (inputs slot) = values slot := by
  obtain ⟨found, table, chosen⟩ := points.lift_finite (fun i => sort (layout.slot i))
    (fun i => degree (layout.slot i)) (fun i => values (layout.slot i))
  let n := max minimum found
  let lift : (show Nat from found) ≤ n := Nat.le_max_right _ _
  let inputs : ∀ slot, ((points.stage n).carrier (sort slot)).At (degree slot) := layout.restore (fun i => points.move lift (table i))
  refine ⟨n, Nat.le_max_left _ _, inputs, ?_⟩
  have atPosition (i : Fin layout.size) :
      ((points.inclusion n).component (sort (layout.slot i))).apply (inputs (layout.slot i)) = values (layout.slot i) :=
    (congrArg (((points.inclusion n).component (sort (layout.slot i))).apply)
      (layout.restore_at (Entry := fun slot => ((points.stage n).carrier (sort slot)).At (degree slot))
        (fun i => points.move lift (table i)) i)).trans
      ((points.include_move lift (table i)).trans (chosen i))
  intro slot
  exact (layout.slot_number slot) ▸ atPosition (layout.number slot)

include layout in
/-- Simultaneous reflection of finite families of equalities on the
    actual directed quotient, with the two given stage representatives. -/
theorem equal_layout {a b : Nat}
    (left : ∀ slot, ((points.stage a).carrier (sort slot)).At (degree slot))
    (right : ∀ slot, ((points.stage b).carrier (sort slot)).At (degree slot))
    (same : ∀ slot, ((points.inclusion a).component (sort slot)).apply (left slot) =
      ((points.inclusion b).component (sort slot)).apply (right slot)) :
    ∃ n : Nat, ∃ first : a ≤ n, ∃ next : b ≤ n,
      ∀ slot, points.move first (left slot) = points.move next (right slot) := by
  obtain ⟨n, first, next, equal⟩ := points.equal_finite (fun i => sort (layout.slot i))
    (fun i => degree (layout.slot i)) (fun i => left (layout.slot i)) (fun i => right (layout.slot i))
    (fun i => same (layout.slot i))
  exact ⟨n, first, next, fun slot => (layout.slot_number slot) ▸ equal (layout.number slot)⟩

end FiniteSupports

section Rows

variable {K : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S K}
  {sig : Signature K} (points : DiagramChain.{m,m,m,0} DirectedStages.natural K)

/-- A fixed union profile presented by rows of growing visibility. -/
structure Tower where
  rows : ∀ depth : Nat, DemandInterpretation (sig.profile C) (points.stage depth)
  step : ∀ {n k : Nat} (le : n ≤ k), DemandInterpretation.Map (rows n) (rows k) (points.advance le)
  functional : ∀ n, TargetEvaluation.Functional (rows n)

namespace Tower

variable (tower : Tower (sig := sig) (C := C) points)

def limit : DemandInterpretation (sig.profile C) points.colimit where
  Row op := (depth : Nat) × (tower.rows depth).Row op
  input {op} data slot := ((points.inclusion data.1).component _).apply ((tower.rows data.1).input (op := op) data.2 slot)
  output {op} data := ((points.inclusion data.1).component _).apply ((tower.rows data.1).output (op := op) data.2)

def inclusion (n : Nat) : DemandInterpretation.Map (tower.rows n) (tower.limit points) (points.inclusion n) where
  row value := ⟨n,value⟩
  input _ _ := rfl
  output _ := rfl

/-- Rows in the directed union are functional when each operation has
    a finite actual operand layout and stage rows are functional. -/
theorem limit_functional (slots : ∀ op : sig.Operation, ConstructorOperands.Layout (sig.head op).inputs.scope.Variable) :
    TargetEvaluation.Functional (tower.limit points) := by
  intro op first next same
  obtain ⟨depth, left, right, found⟩ := equal_layout points (slots op)
    ((sig.head op).inputs.scope.sort) ((sig.head op).inputs.scope.cube)
    ((tower.rows first.1).input first.2) ((tower.rows next.1).input next.2) same
  have aligned : ∀ slot, (tower.rows depth).input ((tower.step left).row first.2) slot =
      (tower.rows depth).input ((tower.step right).row next.2) slot := fun slot =>
    ((tower.step left).input first.2 slot).trans
      ((found slot).trans ((tower.step right).input next.2 slot).symm)
  have equal := tower.functional depth ((tower.step left).row first.2) ((tower.step right).row next.2) aligned
  have moved := ((tower.step left).output first.2).symm.trans (equal.trans ((tower.step right).output next.2))
  exact (points.include_equal_iff _ _).mpr ⟨depth, left, right, moved⟩

end Tower
end Rows



section Eventual

variable {I : Type m} (stable : Nat → I → Prop)
  (later : ∀ {a b}, a ≤ b → ∀ item, stable a item → stable b item)

include later in
private theorem synchronize_list (minimum : Nat) (items : List I)
    (supported : ∀ item ∈ items, ∃ n, minimum ≤ n ∧ stable n item) :
    ∃ n, minimum ≤ n ∧ ∀ item ∈ items, stable n item := by
  induction items with
  | nil =>
    exact ⟨minimum, Nat.le_refl _, fun _ member => (List.not_mem_nil member).elim⟩
  | cons first remaining ih =>
    obtain ⟨firstAt, minLeft, visible⟩ := supported first List.mem_cons_self
    obtain ⟨restAt, _, all⟩ := ih (fun item member => supported item (List.mem_cons_of_mem _ member))
    refine ⟨max firstAt restAt, Nat.le_trans minLeft (Nat.le_max_left _ _), ?_⟩
    intro item member
    rcases List.mem_cons.mp member with rfl | found
    · exact later (Nat.le_max_left _ _) item visible
    · exact later (Nat.le_max_right _ _) item (all item found)

include later in
/-- Every finite cover of demanded observations shares an actual
    depth at or above the prescribed minimum. -/
theorem synchronize (positions : FiniteNamedCompiler.Cover I) (minimum : Nat)
    (supported : ∀ item, ∃ n, minimum ≤ n ∧ stable n item) :
    ∃ n, minimum ≤ n ∧ ∀ item, stable n item := by
  obtain ⟨depth, enough, all⟩ := synchronize_list stable later minimum positions.entries
    (fun item _ => supported item)
  exact ⟨depth, enough, fun item => all item (positions.covers item)⟩

end Eventual

section Evaluation

open BoundSides (CubeSub)

variable {K : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S K}
  {sig : Signature K} (points : DiagramChain.{m,m,m,0} DirectedStages.natural K)
  (tower : Tower (sig := sig) (C := C) points)
  (slots : ∀ op : sig.Operation, FiniteNamedCompiler.Cover (sig.head op).inputs.scope.Variable)

variable {scope : DemandScope.{m,m,m} K} {a : Nat} (env : scope.Env (points.stage a))

private theorem env_advance {b k : Nat} (first : a ≤ b) (next : b ≤ k) :
    (env.map (points.advance first)).map (points.advance next) =
      env.map (points.advance (Nat.le_trans first next)) :=
  funext fun whereAt => points.compose first next (env whereAt)

private theorem evaluation_advance {b k : Nat} (first : a ≤ b) (next : b ≤ k)
    {i d} {expression : DemandTerm (sig.profile C) scope i d} {value : ((points.stage b).carrier i).At d}
    (checked : DemandTerm.Eval (tower.rows b) (env.map (points.advance first)) expression value) :
    DemandTerm.Eval (tower.rows k) (env.map (points.advance (Nat.le_trans first next))) expression
      (points.move next value) :=
  (env_advance points env first next) ▸ checked.map (tower.step next)

include slots in
/-- Reflect an actual evaluation in the tagged union to one finite
    stage, keeping the chosen input representatives from a prescribed
    earlier stage. The needed bound is assembled from actual operand
    covers of the evaluated constructors. -/
theorem evaluation_reflect {i d} (expression : DemandTerm (sig.profile C) scope i d)
    {value : (points.colimit.carrier i).At d}
    (checked : DemandTerm.Eval (tower.limit points) (env.map (points.inclusion a)) expression value) :
    ∃ depth : Nat, ∃ later : a ≤ depth, ∃ answer : ((points.stage depth).carrier i).At d,
      DemandTerm.Eval (tower.rows depth) (env.map (points.advance later)) expression answer ∧
        ((points.inclusion depth).component i).apply answer = value := by
  induction expression with
  | var position =>
    have same := TargetEvaluation.inspect (tower.limit points) (env.map (points.inclusion a)) checked
    exact ⟨a, Nat.le_refl a, points.move (Nat.le_refl a) (env position), .var position,
      (points.include_move (Nat.le_refl a) (env position)).trans same⟩
  | restrict face inner ih =>
    obtain ⟨earlier, reads, same⟩ := TargetEvaluation.inspect (tower.limit points) (env.map (points.inclusion a)) checked
    obtain ⟨depth, later, answer, read, final⟩ := ih reads
    refine ⟨depth, later, ((points.stage depth).carrier _).restrict answer face, .restrict face read, ?_⟩
    exact (((points.inclusion depth).component _).natural answer face).trans
      ((congrArg (fun item => (points.colimit.carrier _).restrict item face) final).trans same)
  | project arrow inner ih =>
    obtain ⟨earlier, reads, same⟩ := TargetEvaluation.inspect (tower.limit points) (env.map (points.inclusion a)) checked
    obtain ⟨depth, later, answer, read, final⟩ := ih reads
    refine ⟨depth, later, ((points.stage depth).arrow arrow).apply answer, .project arrow read, ?_⟩
    exact ((points.inclusion depth).commutes arrow answer).symm.trans
      ((congrArg ((points.colimit.arrow arrow).apply) final).trans same)
  | @call op arguments ih =>
    obtain ⟨row, reads, same⟩ := TargetEvaluation.inspect (tower.limit points) (env.map (points.inclusion a)) checked
    let each (n : Nat) (position : (sig.head op).inputs.scope.Variable) : Prop :=
      ∃ initial : a ≤ n, ∃ comesFrom : row.1 ≤ n,
        DemandTerm.Eval (tower.rows n) (env.map (points.advance initial)) (arguments position)
          (points.move comesFrom ((tower.rows row.1).input row.2 position))
    have stable {first last : Nat} (advance : first ≤ last) (position) (read : each first position) :
        each last position := by
      obtain ⟨start, supplied, witnesses⟩ := read
      refine ⟨Nat.le_trans start advance, Nat.le_trans supplied advance, ?_⟩
      have moved := evaluation_advance points tower env start advance witnesses
      exact Eq.mp (congrArg (fun output =>
        DemandTerm.Eval (tower.rows last) (env.map (points.advance (Nat.le_trans start advance)))
          (arguments position) output) (points.compose supplied advance ((tower.rows row.1).input row.2 position))) moved
    have readable (position : (sig.head op).inputs.scope.Variable) :
        ∃ n, max a row.1 ≤ n ∧ each n position := by
      obtain ⟨depth, initial, answer, result, found⟩ := ih position (reads position)
      obtain ⟨late, fromAnswer, fromRow, same⟩ :=
        (points.include_equal_iff answer ((tower.rows row.1).input row.2 position)).mp found
      have fromStart := Nat.le_trans initial fromAnswer
      have read := evaluation_advance points tower env initial fromAnswer result
      exact ⟨late, Nat.max_le_of_le_of_le fromStart fromRow, fromStart, fromRow, same ▸ read⟩
    obtain ⟨depth, ordered, all⟩ := synchronize each (@stable) (slots op) (max a row.1) readable
    let fromStart : a ≤ depth := Nat.le_trans (Nat.le_max_left _ _) ordered
    let fromRow : row.1 ≤ depth := Nat.le_trans (Nat.le_max_right _ _) ordered
    let rowMap := tower.step fromRow
    let laterRow := rowMap.row row.2
    have applied (position : (sig.head op).inputs.scope.Variable) :
        DemandTerm.Eval (tower.rows depth) (env.map (points.advance fromStart)) (arguments position)
          ((tower.rows depth).input laterRow position) := by
      obtain ⟨start, prior, output⟩ := all position
      exact (rowMap.input row.2 position).symm ▸ output
    refine ⟨depth, fromStart, (tower.rows depth).output laterRow,
      .call arguments laterRow applied, ?_⟩
    exact (congrArg ((points.inclusion depth).component _).apply (rowMap.output row.2)).trans
      ((points.include_move fromRow ((tower.rows row.1).output row.2)).trans same)


include slots in
theorem test_reflect (test : DemandTest (sig.profile C) scope)
    (holds : test.Holds (tower.limit points) (env.map (points.inclusion a))) :
    ∃ depth : Nat, ∃ later : a ≤ depth, test.Holds (tower.rows depth) (env.map (points.advance later)) := by
  cases test with
  | defined expression =>
    obtain ⟨_, evaluated⟩ := holds
    obtain ⟨depth, later, answer, read, _⟩ := evaluation_reflect points tower slots env expression evaluated
    exact ⟨depth, later, answer, read⟩
  | equal left right =>
    obtain ⟨value, first, next⟩ := holds
    obtain ⟨leftAt, leftMove, leftValue, leftRead, leftSeen⟩ := evaluation_reflect points tower slots env left first
    obtain ⟨rightAt, rightMove, rightValue, rightRead, rightSeen⟩ := evaluation_reflect points tower slots env right next
    obtain ⟨depth, fromLeft, fromRight, equal⟩ :=
      (points.include_equal_iff leftValue rightValue).mp (leftSeen.trans rightSeen.symm)
    let later : a ≤ depth := Nat.le_trans leftMove fromLeft
    refine ⟨depth, later, points.move fromLeft leftValue, ?_, ?_⟩
    · exact evaluation_advance points tower env leftMove fromLeft leftRead
    · exact Eq.mpr (congrArg (fun value =>
        DemandTerm.Eval (tower.rows depth) (env.map (points.advance later)) right value) equal)
        (evaluation_advance points tower env rightMove fromRight rightRead)

include slots in
/-- Finitely many actual dependent tests can be reflected together
    above any required depth of visibility. -/
theorem tests_reflect {I : Type m} (positions : FiniteNamedCompiler.Cover I)
    (minimum : Nat) (tests : I → DemandTest (sig.profile C) scope)
    (checking : ∀ guard, (tests guard).Holds (tower.limit points) (env.map (points.inclusion a))) :
    ∃ depth, minimum ≤ depth ∧ ∃ later : a ≤ depth,
      ∀ guard, (tests guard).Holds (tower.rows depth) (env.map (points.advance later)) := by
  let check (depth : Nat) (guard : I) : Prop :=
    ∃ later : a ≤ depth, (tests guard).Holds (tower.rows depth) (env.map (points.advance later))
  have stable {earlier later : Nat} (advance : earlier ≤ later) (guard : I) (holds : check earlier guard) :
      check later guard := by
    obtain ⟨toHere, witness⟩ := holds
    exact ⟨Nat.le_trans toHere advance,
      (env_advance points env toHere advance) ▸ DemandTest.holds_map (tower.step advance) witness⟩
  have supported (guard : I) : ∃ depth, max a minimum ≤ depth ∧ check depth guard := by
    obtain ⟨seen, first, witnessed⟩ := test_reflect points tower slots env (tests guard) (checking guard)
    let bound := max (max a minimum) seen
    exact ⟨bound, Nat.le_max_left _ _, stable (Nat.le_max_right _ _) guard ⟨first,witnessed⟩⟩
  obtain ⟨depth, bound, all⟩ := synchronize check (@stable) positions (max a minimum) supported
  refine ⟨depth, Nat.le_trans (Nat.le_max_right _ _) bound, Nat.le_trans (Nat.le_max_left _ _) bound, ?_⟩
  intro guard
  obtain ⟨_, witness⟩ := all guard
  exact witness

end Evaluation

section ActualLayouts

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

variable {K : SortCategory.{m,m}} {SortLabel VarLabel Token Root RootLabel : Type m}
  {sorts : Names SortLabel K.Obj} {headers : ProfileCompiler.Table SortLabel VarLabel Token Root RootLabel}
  {body : Body (J := K) headers} (written : WrittenLayouts body)
  (checked : ProfileCompiler.Table.Checked sorts headers)

/-- Finite retained slots are obtained from the actual written
    layouts and the exact checked header, including external branches. -/
noncomputable def finiteProfiles :
    ∀ op : checked.signature.Operation, AdaptiveGuards.ArityLayout (checked.signature.head op).inputs :=
  let found := (written.read_exact sorts).trans
    (ProfileCompiler.Table.check_replay sorts headers Assembly.classical Assembly.classical_complete checked)
  let aligned := Classical.choose (Option.map_eq_some_iff.mp found)
  let equal := (Classical.choose_spec (Option.map_eq_some_iff.mp found)).2
  cast (congrArg (fun header : ProfileCompiler.Table.Checked sorts headers =>
    ∀ op : header.signature.Operation, AdaptiveGuards.ArityLayout (header.signature.head op).inputs) equal)
    (written.resolved aligned).profiles

end ActualLayouts

section VisibleRows

variable {K : SortCategory.{m,m}} {Sk : DirectedStages.{m}} {chain : DiagramChain.{m,m,m,m} Sk K}
  (book : Catalogue.{m,0} Nat K) {Y Z : Diagram.{m,m,m} K}

private def shown (n : Nat) (op : book.signature.Operation) (visible : book.birth op ≤ n) :
    (book.signatureAt n).Operation :=
  ⟨⟨op.1,visible⟩,op.2⟩

private def exposeRows {n : Nat} (prefixRows : book.AtRows chain n Y) : book.UnionRows chain Y where
  Row op := (visible : PLift (book.birth op ≤ n)) × prefixRows.Row (shown book n op visible.down)
  input row slot := prefixRows.input row.2 slot
  output row := prefixRows.output row.2

private def exposeStep {n k : Nat} (le : n ≤ k)
    {first : book.AtRows chain n Y} {next : book.AtRows chain k Z} {arrow : DiagramMap Y Z}
    (strict : DemandInterpretation.Map first (Catalogue.restrictAlong le next) arrow) :
    DemandInterpretation.Map (exposeRows book first) (exposeRows book next) arrow where
  row value := ⟨⟨Nat.le_trans value.1.down le⟩, strict.row value.2⟩
  input value place := strict.input value.2 place
  output value := strict.output value.2

private theorem expose_functional {n : Nat} (rows : book.AtRows chain n Y)
    (functional : TargetEvaluation.Functional rows) :
    TargetEvaluation.Functional (exposeRows book rows) := by
  intro op first next same
  exact functional first.2 next.2 same


private def idDiagram (Y : Diagram.{m,m,m} K) : DiagramMap Y Y :=
  ⟨fun i => Map.identityMap (Y.carrier i), fun _ _ => rfl⟩

private def exposeRead {n : Nat} (rows : book.AtRows chain n Y) :
    DemandInterpretation.Map (Catalogue.restrict n (exposeRows book rows)) rows (idDiagram Y) where
  row value := value.2
  input _ _ := rfl
  output _ := rfl

private def exposeWrite {n : Nat} (rows : book.AtRows chain n Y) :
    DemandInterpretation.Map rows (Catalogue.restrict n (exposeRows book rows)) (idDiagram Y) where
  row {op} value := ⟨⟨op.1.property⟩,value⟩
  input _ _ := rfl
  output _ := rfl

private theorem expose_tests_iff {n : Nat} (rows : book.AtRows chain n Y) {arity : Arity K}
    (ctx : Context (book.signatureAt n) arity) (env : arity.scope.Env Y) :
    let rename := fun root : book.Visible n => root.val
    let widened := OperationReindex.context book.signature rename ctx
    (∀ guard, (widened.test chain guard).Holds (exposeRows book rows) env) ↔
      ∀ guard, (ctx.test chain guard).Holds rows env := by
  dsimp only
  let rename := fun root : book.Visible n => root.val
  constructor
  · intro all prior
    obtain ⟨new, same⟩ := OperationReindex.oldGuard_onto book.signature rename ctx prior
    have check := all new
    rw [OperationReindex.context_test, same] at check
    exact DemandTest.holds_map (exposeRead book rows)
      ((OperationReindex.test_iff book.signature rename (exposeRows book rows) (env := env) (ctx.test chain prior)).mpr check)
  · intro all new
    let prior := OperationReindex.oldGuard book.signature rename ctx new
    rw [OperationReindex.context_test]
    exact (OperationReindex.test_iff book.signature rename (exposeRows book rows) (env := env) (ctx.test chain prior)).mp
      (DemandTest.holds_map (exposeWrite book rows) (all prior))

private theorem expose_domain_tests_iff (presentation : OrderedUnion.Written book) {n : Nat}
    (rows : book.AtRows chain n Y) (op : (book.signatureAt n).Operation)
    (env : (book.signatureAt n).head op |>.inputs.scope.Env Y) :
    (∀ guard, ((presentation.unionDomains.context (book.intoUnion op)).test chain guard).Holds
      (exposeRows book rows) env) ↔
      ∀ guard, ((presentation.prefixDomains n).context op |>.test chain guard).Holds rows env := by
  let admissible (ctx : Context book.signature ((book.signatureAt n).head op).inputs) :=
    ∀ guard, (ctx.test chain guard).Holds (exposeRows book rows) env
  exact (Iff.of_eq (congrArg admissible (presentation.domains_exact n op))).trans
    (expose_tests_iff book rows ((presentation.prefixDomains n).context op) env)


private theorem visible_eligible (presentation : OrderedUnion.Written book) {n : Nat}
    (rows : book.AtRows chain n Y) (full : FullTarget rows ((presentation.prefixDomains n).templates chain))
    (op : (book.signatureAt n).Operation) (env : ((book.signatureAt n).head op).inputs.scope.Env Y)
    (tests : ∀ guard, ((presentation.unionDomains.context (book.intoUnion op)).test chain guard).Holds
      (exposeRows book rows) env) :
    ∃ row : (exposeRows book rows).Row (book.intoUnion op),
      ∀ slot, (exposeRows book rows).input row slot = env slot := by
  have inherited := (expose_domain_tests_iff book presentation rows op env).mp tests
  obtain ⟨row, specified⟩ := full.eligible (op := op) env inherited
  exact ⟨⟨⟨op.1.property⟩,row⟩,specified⟩

private theorem visible_reverse (presentation : OrderedUnion.Written book) {n : Nat}
    (rows : book.AtRows chain n Y) (full : FullTarget rows ((presentation.prefixDomains n).templates chain))
    (op : book.signature.Operation) (row : (exposeRows book rows).Row op) :
    ∀ guard, ((presentation.unionDomains.context op).test chain guard).Holds
      (exposeRows book rows) (fun slot => (exposeRows book rows).input row slot) := by
  let selected := shown book n op row.1.down
  exact (expose_domain_tests_iff book presentation rows selected _).mpr (full.reverse row.2)


private def exposeEarlier {n k : Nat} (reach : n ≤ k) (rows : book.AtRows chain k Y) :
    DemandInterpretation.Map (Catalogue.restrictAlong reach rows) (Catalogue.restrict n (exposeRows book rows))
      (idDiagram Y) where
  row {op} value := ⟨⟨Nat.le_trans op.1.property reach⟩,value⟩
  input _ _ := rfl
  output _ := rfl

private theorem exposed_compute {n k : Nat} (reach : n ≤ k) (rows : book.AtRows chain k Y)
    {i d} (equation : Signature.Equation (book.signatureAt n) i d)
    (computes : PresentationEquivalence.Observation.Computes (Catalogue.restrictAlong reach rows) equation) :
    PresentationEquivalence.Observation.Computes (exposeRows book rows)
      (OperationReindex.equation book.signature (fun root : book.Visible n => root.val) equation) := by
  apply (OperationReindex.equation_iff book.signature (fun root : book.Visible n => root.val)
    (exposeRows book rows) equation).mp
  intro visible
  exact (computes visible.2).map (exposeEarlier book reach rows)

end VisibleRows

section Printed

variable {Label Var Token Initial Fresh : Type m} {S : DirectedStages.{m}}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Initial] [DecidableEq Fresh]
  (raw : NumericSortCompiler.Table Label) (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
  (C : DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  (start : State (Var := Var) (Token := Token) raw bounded laws C Initial)
  (blocks : ∀ n, Block Label Var Token Initial Fresh n)
  (accepted : ∀ n, (execute raw bounded laws C start blocks n).isSome)

set_option hygiene false in
local notation "J" => (raw.restore bounded).category laws
set_option hygiene false in
local notation "Book" => catalogue raw bounded laws C start blocks accepted
set_option hygiene false in
local notation "Whole" => written raw bounded laws C start blocks accepted

noncomputable def unionArity (op : (Book).signature.Operation) :
    AdaptiveGuards.ArityLayout ((Book).signature.head op).inputs :=
  letI := namesEq (Initial := Initial) (Fresh := Fresh) op.1.1
  let atDepth := (realized raw bounded laws C start blocks accepted op.1.1).val.state
  let actual := bornOperation raw bounded laws C start blocks accepted op
  finiteProfiles atDepth.layouts atDepth.compiled.headers actual

noncomputable def unionSlots (op : (Book).signature.Operation) :
    ConstructorOperands.Layout ((Book).signature.head op).inputs.scope.Variable :=
  (unionArity raw bounded laws C start blocks accepted op).layout

noncomputable def prefixGuards (n : Nat) (op : ((Book).signatureAt n).Operation) :
    FiniteNamedCompiler.Cover (((Whole).prefixDomains n).context op).Guard :=
  (unionArity raw bounded laws C start blocks accepted ((Book).intoUnion op)).finite.guards
    (((Whole).prefixDomains n).context op)

variable {X : Diagram.{m,m,m} J} (seed : (Book).AtRows C 0 X)

set_option hygiene false in
local notation "Family" => prefixes raw bounded laws C start blocks accepted seed
set_option hygiene false in
local notation "Points" => carriers raw bounded laws C start blocks accepted seed

/-- Extend each actual prefix model to the union profile by keeping
    only its visible rows. -/
noncomputable def stageRows (n : Nat) : DemandInterpretation ((Book).signature.profile C) ((Points).stage n) :=
  exposeRows (Book) ((Family).model n).rows

set_option hygiene false in
local notation "Partial(" n ")" => stageRows raw bounded laws C start blocks accepted seed n

noncomputable def partialStep {n k : Nat} (le : n ≤ k) :
    DemandInterpretation.Map (Partial(n)) (Partial(k)) ((Points).advance le) :=
  exposeStep (Book) le ((Family).arrow le).strict

theorem partial_functional (n : Nat) : TargetEvaluation.Functional (Partial(n)) :=
  expose_functional (Book) ((Family).model n).rows ((Family).full n).functional

noncomputable def actualTower : Tower (sig := (Book).signature) (C := C) (Points) :=
  ⟨stageRows raw bounded laws C start blocks accepted seed, fun le =>
    partialStep raw bounded laws C start blocks accepted seed le,
    partial_functional raw bounded laws C start blocks accepted seed⟩

set_option hygiene false in
local notation "Actual" => actualTower raw bounded laws C start blocks accepted seed

noncomputable def limitRows : (Book).UnionRows C (Points).colimit := (Actual).limit (Points)

set_option hygiene false in
local notation "Limit" => limitRows raw bounded laws C start blocks accepted seed

noncomputable def prefixInclusion (n : Nat) :
    DemandInterpretation.Map ((Family).model n).rows (Catalogue.restrict n (Limit)) ((Points).inclusion n) where
  row {op} value := ⟨n, ⟨⟨op.1.property⟩,value⟩⟩
  input _ _ := rfl
  output _ := rfl

theorem limit_represented (op : (Book).signature.Operation) (value : (Limit).Row op) :
    ∃ n : Nat, ∃ visible : (Book).birth op ≤ n,
      ∃ prior : ((Family).model n).rows.Row (shown (Book) n op visible),
        (prefixInclusion raw bounded laws C start blocks accepted seed n).row prior = value := by
  rcases value with ⟨depth,⟨⟨shown⟩,row⟩⟩
  exact ⟨depth,shown,row,rfl⟩

theorem limit_functional : TargetEvaluation.Functional (Limit) :=
  (Actual).limit_functional (Points) (unionSlots raw bounded laws C start blocks accepted)


noncomputable def unionGuards (op : (Book).signature.Operation) :
    FiniteNamedCompiler.Cover ((Whole).unionDomains.context op).Guard :=
  (unionArity raw bounded laws C start blocks accepted op).finite.guards ((Whole).unionDomains.context op)

set_option hygiene false in
local notation "Slots" => fun op => AdaptiveGuards.ArityLayout.cover (unionSlots raw bounded laws C start blocks accepted op)

/-- Every admissible operand environment of the real printed limit
    already has a representative row in one actual prefix. -/
theorem limit_eligible (op : (Book).signature.Operation)
    (env : ((Book).signature.head op).inputs.scope.Env (Points).colimit)
    (holds : ∀ guard, (((Whole).unionDomains.context op).test C guard).Holds (Limit) env) :
    ∃ row : (Limit).Row op, ∀ slot, (Limit).input row slot = env slot := by
  let scope := ((Book).signature.head op).inputs.scope
  obtain ⟨a, _, representatives, visible⟩ := lift_layout (Points)
    (unionSlots raw bounded laws C start blocks accepted op) scope.sort scope.cube ((Book).birth op) env
  let earlier : scope.Env ((Points).stage a) := representatives
  have read : earlier.map ((Points).inclusion a) = env := funext visible
  let tests := ((Whole).unionDomains.context op).test C
  have checked : ∀ guard, (tests guard).Holds (Limit) (earlier.map ((Points).inclusion a)) :=
    read.symm ▸ holds
  obtain ⟨b, birth, after, findings⟩ := tests_reflect (Points) (Actual) (Slots) earlier
    (unionGuards raw bounded laws C start blocks accepted op) ((Book).birth op) tests checked
  let view := shown (Book) b op birth
  obtain ⟨row, inputs⟩ := visible_eligible (Book) (Whole) ((Family).model b).rows ((Family).full b)
    view (earlier.map ((Points).advance after)) findings
  refine ⟨⟨b,row⟩, ?_⟩
  intro slot
  exact (congrArg (((Points).inclusion b).component (scope.sort slot)).apply (inputs slot)).trans
    (((Points).include_move after (representatives slot)).trans (visible slot))

theorem limit_reverse (op : (Book).signature.Operation) (row : (Limit).Row op) :
    ∀ guard, (((Whole).unionDomains.context op).test C guard).Holds (Limit)
      (fun slot => (Limit).input row slot) := by
  rcases row with ⟨n,row⟩
  intro guard
  have earlier := visible_reverse (Book) (Whole) ((Family).model n).rows ((Family).full n) op row guard
  exact DemandTest.holds_map ((Actual).inclusion (Points) n) earlier

/-- The actual pointwise carrier quotient has all and only the
    admitted rows, with no external supports or typing witnesses. -/
theorem limit_full : FullTarget (Limit) ((Whole).unionDomains.templates C) :=
  ⟨limit_functional raw bounded laws C start blocks accepted seed,
    fun {op} => limit_eligible raw bounded laws C start blocks accepted seed op,
    fun {op} => limit_reverse raw bounded laws C start blocks accepted seed op⟩


/-- Each law at a finite prefix holds on every represented row of
    the limit, even when the row and the law entered at different
    stages. Evaluate at a common later actual model. -/
theorem limit_computes : (Whole).union.RowsCompute (Limit) := by
  intro i d law
  obtain ⟨n, old, exactEq⟩ := (Whole).law_from_prefix law
  let localEq := ((Whole).presentationAt n).equation old
  let equation := OperationReindex.equation (Book).signature (fun root : (Book).Visible n => root.val) localEq
  change PresentationEquivalence.Observation.Computes (Limit) ((Whole).union.equation law)
  apply Eq.mpr (congrArg (PresentationEquivalence.Observation.Computes (Limit)) exactEq)
  intro row
  let common := max n row.1
  let lawVisible : n ≤ common := Nat.le_max_left _ _
  let rowVisible : row.1 ≤ common := Nat.le_max_right _ _
  let transport := (Actual).step rowVisible
  let moved := transport.row row.2
  have correct := ((Whole).rows_along lawVisible _ ((Family).computes common)) old
  have evidence := exposed_compute (Book) lawVisible ((Family).model common).rows localEq correct moved
  have atLimit := evidence.map ((Actual).inclusion (Points) common)
  have inputs : (fun whereAt => (((Points).inclusion common).component _).apply
        (((Actual).rows common).input moved whereAt)) =
      (fun whereAt => (Limit).input row whereAt) :=
    funext fun whereAt =>
      (congrArg (((Points).inclusion common).component _).apply (transport.input row.2 whereAt)).trans
        ((Points).include_move rowVisible (((Actual).rows row.1).input row.2 whereAt))
  have output : (((Points).inclusion common).component _).apply (((Actual).rows common).output moved) =
        (Limit).output row :=
    (congrArg (((Points).inclusion common).component _).apply (transport.output row.2)).trans
      ((Points).include_move rowVisible (((Actual).rows row.1).output row.2))
  have watched := (((equation.lower C).observe_map ((Points).inclusion common)
      (((Actual).rows common).output moved)).symm.trans
        (congrArg (equation.lower C).observe output))
  exact inputs ▸ watched ▸ atLimit


private noncomputable def seedUnit : DiagramMap X (Points).colimit :=
  composeMap ((Family).unit 0) ((Points).inclusion (0 : Nat))

private theorem seed_agrees (n : Nat) :
    composeMap ((Family).unit n) ((Points).inclusion n) =
      seedUnit raw bounded laws C start blocks accepted seed := by
  let zero := Nat.zero_le n
  have agrees := congrArg (fun map : DiagramMap X ((Points).stage n) =>
    composeMap map ((Points).inclusion n)) ((Family).unit_natural zero)
  have moves : composeMap ((Family).arrow zero).map ((Points).inclusion n) = (Points).inclusion (0 : Nat) := by
    apply DiagramMap.ext_components
    intro i d cell
    exact ((Points).include_move zero cell)
  exact agrees.symm.trans (congrArg (fun move : DiagramMap ((Points).stage (0 : Nat)) (Points).colimit =>
    composeMap ((Family).unit 0) move) moves)

private noncomputable def seed_map :
    DemandInterpretation.Map seed (Catalogue.restrict 0 (Limit))
      (seedUnit raw bounded laws C start blocks accepted seed) := by
  let assigned := composeRows ((Family).carries 0) (prefixInclusion raw bounded laws C start blocks accepted seed 0)
  have restored := OrderedUnion.restrict_seedRows seed
  exact Eq.mp (congrArg (fun original =>
    DemandInterpretation.Map original (Catalogue.restrict 0 (Limit)) (seedUnit raw bounded laws C start blocks accepted seed)) restored)
    assigned

/-- The actual pointwise carrier colimit with its stage-tagged
    rows is a full seeded union model for the finite written grammar. -/
noncomputable def realizedColimit : PrintedUnionColimit.ColimitRows raw bounded laws C start blocks accepted seed where
  rows := Limit
  full := limit_full raw bounded laws C start blocks accepted seed
  computes := limit_computes raw bounded laws C start blocks accepted seed
  unit := seedUnit raw bounded laws C start blocks accepted seed
  unitRows := seed_map raw bounded laws C start blocks accepted seed
  inclusions := prefixInclusion raw bounded laws C start blocks accepted seed
  agrees := seed_agrees raw bounded laws C start blocks accepted seed
  represented := limit_represented raw bounded laws C start blocks accepted seed

set_option hygiene false in
local notation "Union" => PrintedUnionColimit.union raw bounded laws C start blocks accepted seed
set_option hygiene false in
local notation "Comparison" => PrintedUnionColimit.carrierComparison raw bounded laws C start blocks accepted seed

/-- The canonical comparison from the pointwise filtered colimit
    of finite printed prefix carriers to the canonical union
    carrier has a two-sided strict seeded inverse. -/
theorem carrier_isomorphism :
    ∃ inverse : DiagramMap (Union).carrier (Points).colimit,
      composeMap (Comparison) inverse = idDiagram (Points).colimit ∧
      composeMap inverse (Comparison) = idDiagram (Union).carrier :=
  PrintedUnionColimit.ColimitRows.comparison_isomorphism raw bounded laws C start blocks accepted seed
    (realizedColimit raw bounded laws C start blocks accepted seed)


/-- The inverse to the canonical carrier comparison preserves the
    actual union rows and the original assigned seed. -/
theorem strict_inverse :
    ∃ inverse : DiagramMap (Union).carrier (Points).colimit,
      Nonempty (DemandInterpretation.Map (Union).rows (Limit) inverse) ∧
      composeMap (Union).unit inverse = seedUnit raw bounded laws C start blocks accepted seed ∧
      composeMap (Comparison) inverse = idDiagram (Points).colimit ∧
      composeMap inverse (Comparison) = idDiagram (Union).carrier := by
  let actual := realizedColimit raw bounded laws C start blocks accepted seed
  let model := actual.view raw bounded laws C start blocks accepted seed
  obtain ⟨inverse, _, right⟩ := carrier_isomorphism raw bounded laws C start blocks accepted seed
  obtain ⟨strict, left⟩ := (PrintedUnionColimit.strict_carrier_factor_iff raw bounded laws C start blocks accepted
    seed model (idDiagram (Points).colimit)).mpr
      (fun n => ⟨⟨actual.inclusions n⟩, actual.agrees n⟩)
  have first := congrArg (fun head : DiagramMap (Union).carrier (Union).carrier => composeMap head strict.val) right.symm
  have next := congrArg (fun tail : DiagramMap (Points).colimit (Points).colimit => composeMap inverse tail) left
  have one : strict.val = inverse := first.trans next
  exact ⟨strict.val, strict.property.1, strict.property.2, left,
    (congrArg (fun map => composeMap map (Comparison)) one).trans right⟩

end Printed

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedFiniteCarrier
