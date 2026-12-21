import CubicalSignatureAcceptedPrefixFamilies

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open ProfileCompiler.Independent
open ProfileCompiler.Independent.AppendConstruction
open FiniteAppendTower (Stage Step Chain)

universe m u

namespace AcceptedBranchFamilies

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver

variable {original a b d : StageType} {X : Diagram.{m,m,m} J} (seed : original.Rows X)

private def identity {carrier : Diagram.{m,m,m} J} : DiagramMap carrier carrier where
  component i := Map.identityMap (carrier.carrier i)
  commutes _ _ := rfl

private def rowIdentity {stage : StageType} {carrier : Diagram.{m,m,m} J} (rows : stage.Rows carrier) :
    DemandInterpretation.Map rows rows identity where
  row row := row
  input _ _ := rfl
  output _ := rfl

/-- Nodes are literal accepted compiler histories from the original
    certificate. A model of a node carries the exact original rows. -/
structure Model (history : Chain original a) where
  carrier : Diagram.{m,m,m} J
  rows : a.Rows carrier
  full : a.Full rows
  unit : DiagramMap X carrier
  carries : DemandInterpretation.Map seed (history.reduct rows) unit

namespace Model

variable {seed} {first : Chain original a} {middle : Chain original b} {last : Chain original d}

/-- A strict comparison into the restriction along an actual suffix. -/
structure Arrow (source : Model seed first) (target : Model seed middle) (suffix : Chain a b) where
  map : DiagramMap source.carrier target.carrier
  strict : DemandInterpretation.Map source.rows (suffix.reduct target.rows) map
  agrees : composeMap source.unit map = target.unit

def Arrow.id (source : Model seed first) : Arrow source source .nil :=
  ⟨identity, rowIdentity source.rows, rfl⟩

def Arrow.comp {source : Model seed first} {mid : Model seed middle} {target : Model seed last}
    {left : Chain a b} {right : Chain b d} (before : Arrow source mid left) (next : Arrow mid target right) :
    Arrow source target (left.concat right) :=
  ⟨composeMap before.map next.map, (left.concat_reduct right target.rows).symm ▸
    composeRows before.strict (left.restrictMap next.strict),
    (congrArg (fun map => composeMap map next.map) before.agrees).trans next.agrees⟩

end Model

/-- Complete once in the actual compiler certificate of a node. -/
noncomputable def complete (history : Chain original a) : Model seed history where
  carrier := (history.oneShot seed).carrier
  rows := (history.oneShot seed).rows
  full := history.oneShot_full seed
  unit := history.oneShotUnit seed
  carries := history.oneShotUnitRows seed

variable {seed}

private def restrictModel (first : Chain original a) (suffix : Chain a b)
    (target : Model seed (first.concat suffix)) : Model seed first where
  carrier := target.carrier
  rows := suffix.reduct target.rows
  full := suffix.reduct_full target.rows target.full
  unit := target.unit
  carries := (first.concat_reduct suffix target.rows) ▸ target.carries

/-- Complete at a node and factor into the exact restriction of any of
    its descendant targets, under the original assignment. -/
theorem complete_initial (first : Chain original a) (suffix : Chain a b)
    (target : Model seed (first.concat suffix)) :
    ∃ factor : Model.Arrow (complete seed first) target suffix,
      ∀ other : Model.Arrow (complete seed first) target suffix, other.map = factor.map := by
  let restricted := restrictModel first suffix target
  obtain ⟨map, ⟨strict⟩, agrees, unique⟩ := first.oneShot_initial seed restricted.rows restricted.full
    restricted.unit restricted.carries
  exact ⟨⟨map, strict, agrees⟩, fun other => unique other.map other.strict other.agrees⟩

noncomputable def compare (first : Chain original a) (suffix : Chain a b)
    (target : Model seed (first.concat suffix)) : Model.Arrow (complete seed first) target suffix :=
  Classical.choice (by
    obtain ⟨factor, _⟩ := complete_initial first suffix target
    exact ⟨factor⟩)

theorem compare_unique (first : Chain original a) (suffix : Chain a b) (target : Model seed (first.concat suffix))
    (other : Model.Arrow (complete seed first) target suffix) : other.map = (compare first suffix target).map := by
  obtain ⟨_, unique⟩ := complete_initial first suffix target
  exact (unique other).trans (unique (compare first suffix target)).symm

variable (seed)

/-- For the rooted tree of actual histories, specify only the models
    and their strict maps for immediate accepted appends. Different
    branches may use different carriers and full models. -/
structure Family where
  model : ∀ {stage : StageType}, (history : Chain original stage) → Model seed history
  edge : ∀ {stage : StageType} (history : Chain original stage) (step : Step stage),
    Model.Arrow (model history) (model (history.snoc step)) (Chain.snoc .nil step)

noncomputable def canonical : Family seed where
  model := complete seed
  edge history step := compare history (Chain.snoc .nil step) (complete seed (history.snoc step))

namespace Family

variable {seed}

/-- Follow any branch by composing its actual strict append bridges. -/
def walk (family : Family seed) (first : Chain original a) :
    {terminal : StageType} → (suffix : Chain a terminal) →
      Model.Arrow (family.model first) (family.model (first.concat suffix)) suffix
  | _, .nil => Model.Arrow.id (family.model first)
  | _, .snoc earlier step => (walk family first earlier).comp (family.edge (first.concat earlier) step)

private def extendWalk (family : Family seed) (first : Chain original a) (step : Step b)
    (prior : Σ history : Chain original b, DiagramMap (family.model first).carrier (family.model history).carrier) :
    Σ history : Chain original step.next, DiagramMap (family.model first).carrier (family.model history).carrier :=
  ⟨prior.1.snoc step, composeMap prior.2 (family.edge prior.1 step).map⟩

/-- Regrouping a branch preserves its exact terminal compiler history
    and its composite diagram map. Its strict row component is typed
    against the reduct along each actual suffix. -/
theorem walk_compose (family : Family seed) (first : Chain original a)
    (left : Chain a b) (right : Chain b d) :
    (⟨(first.concat left).concat right,
      ((family.walk first left).comp (family.walk (first.concat left) right)).map⟩ :
      Σ history : Chain original d, DiagramMap (family.model first).carrier (family.model history).carrier) =
    ⟨first.concat (left.concat right), (family.walk first (left.concat right)).map⟩ := by
  induction right with
  | nil => rfl
  | snoc earlier step ih => exact congrArg (extendWalk family first step) ih

/-- Naturality on immediate branches suffices for naturality along every
    finite suffix. The equalities are of underlying diagram maps. -/
structure Hom (source target : Family seed) where
  component : ∀ {stage : StageType} (history : Chain original stage),
    Model.Arrow (source.model history) (target.model history) .nil
  natural : ∀ {stage : StageType} (history : Chain original stage) (step : Step stage),
    composeMap (source.edge history step).map (component (history.snoc step)).map =
      composeMap (component history).map (target.edge history step).map

theorem Hom.walk_natural {source target : Family seed} (map : Hom source target)
    (first : Chain original a) (suffix : Chain a b) :
    composeMap (source.walk first suffix).map (map.component (first.concat suffix)).map =
      composeMap (map.component first).map (target.walk first suffix).map := by
  induction suffix with
  | nil => rfl
  | snoc earlier step ih =>
    let atEarlier := (source.walk first earlier).map
    let after := (target.edge (first.concat earlier) step).map
    have branch := congrArg (composeMap atEarlier) (map.natural (first.concat earlier) step)
    exact branch.trans (congrArg (fun factor => composeMap factor after) ih)

end Family

/-- The canonical branch family is initial: each full compatible target
    receives one natural strict interpretation up to its diagram maps. -/
noncomputable def initialMap (target : Family seed) : Family.Hom (canonical seed) target where
  component history := compare history .nil (target.model history)
  natural history step := by
    let suffix := Chain.snoc .nil step
    let fromCanon := (canonical seed).edge history step
    let fromTarget := target.edge history step
    let left := fromCanon.comp (compare (history.snoc step) .nil (target.model (history.snoc step)))
    let right := (compare history .nil (target.model history)).comp fromTarget
    exact (compare_unique history suffix (target.model (history.snoc step)) left).trans
      (compare_unique history suffix (target.model (history.snoc step)) right).symm

theorem initial_family (target : Family seed) :
    ∃ map : Family.Hom (canonical seed) target,
      ∀ (other : Family.Hom (canonical seed) target) {stage : StageType} (history : Chain original stage),
        (other.component history).map = (map.component history).map :=
  ⟨initialMap seed target, fun other _ history =>
    compare_unique history .nil (target.model history) (other.component history)⟩

/-- A canonical composite along an actual branch is its unique strict
    relative factor into the descendant's exact reduct. -/
theorem canonical_walk (first : Chain original a) (suffix : Chain a b) :
    ((canonical seed).walk first suffix).map =
      (compare first suffix (complete seed (first.concat suffix))).map :=
  compare_unique first suffix _ ((canonical seed).walk first suffix)

section AncestorScope

variable (first : Chain original a)

set_option hygiene false in
local notation "Ancestor" => complete seed first
set_option hygiene false in
local notation "AncestorRows" => (Ancestor).rows

private noncomputable def rebaseModel (family : Family seed) (suffix : Chain a b) : Model AncestorRows suffix :=
  let after := family.model (first.concat suffix)
  let fromAncestor := compare first suffix after
  ⟨after.carrier, after.rows, after.full, fromAncestor.map, fromAncestor.strict⟩

/-- The whole subtree above an actual ancestor can be read under its
    completed rows. Every branch receives the same ancestor seed. -/
noncomputable def rebase (family : Family seed) : Family AncestorRows where
  model := rebaseModel seed first family
  edge suffix step := by
    let joined := family.edge (first.concat suffix) step
    let oldUnit := compare first suffix (family.model (first.concat suffix))
    let next := family.model ((first.concat suffix).snoc step)
    have agrees := compare_unique first (suffix.snoc step) next (oldUnit.comp joined)
    exact ⟨joined.map, joined.strict, agrees⟩

private noncomputable def attachSeed (suffix : Chain a b) (target : Model AncestorRows suffix) :
    Model seed (first.concat suffix) where
  carrier := target.carrier
  rows := target.rows
  full := target.full
  unit := composeMap (Ancestor).unit target.unit
  carries := (first.concat_reduct suffix target.rows).symm ▸
    composeRows (Ancestor).carries (first.restrictMap target.carries)

/-- A descendant completed directly over the original seed is also
    initial at its own presentation over the completed ancestor rows. -/
theorem rebased_complete_initial (suffix : Chain a b) (target : Model AncestorRows suffix) :
    let source := (rebase seed first (canonical seed)).model suffix
    ∃ factor : Model.Arrow source target .nil,
      ∀ other : Model.Arrow source target .nil, other.map = factor.map := by
  let node := first.concat suffix
  let attached := attachSeed seed first suffix target
  let intoNode := compare first suffix (complete seed node)
  let intoTarget : Model.Arrow (Ancestor) attached suffix := ⟨target.unit, target.carries, rfl⟩
  obtain ⟨factor, unique⟩ := complete_initial node .nil attached
  have agrees : composeMap intoNode.map factor.map = target.unit :=
    (compare_unique first suffix attached (intoNode.comp factor)).trans
      (compare_unique first suffix attached intoTarget).symm
  refine ⟨⟨factor.map, factor.strict, agrees⟩, ?_⟩
  intro other
  have overOriginal : composeMap (complete seed node).unit other.map = attached.unit :=
    (congrArg (fun unit => composeMap unit other.map) intoNode.agrees).symm.trans
      (congrArg (composeMap (Ancestor).unit) other.agrees)
  exact unique ⟨other.map, other.strict, overOriginal⟩

private theorem rebased_compare_unique (suffix : Chain a b) (target : Model AncestorRows suffix)
    (left right : Model.Arrow ((rebase seed first (canonical seed)).model suffix) target .nil) :
    left.map = right.map := by
  obtain ⟨_, unique⟩ := rebased_complete_initial seed first suffix target
  exact (unique left).trans (unique right).symm

private noncomputable def fromRebased (family : Family AncestorRows) (suffix : Chain a b) :
    Model.Arrow ((rebase seed first (canonical seed)).model suffix) (family.model suffix) .nil :=
  Classical.choice (by
    obtain ⟨factor, _⟩ := rebased_complete_initial seed first suffix (family.model suffix)
    exact ⟨factor⟩)

/-- The directly completed family restricted above the ancestor is
    initial as a whole family under those literal ancestor rows. -/
noncomputable def rebasedInitialMap (target : Family AncestorRows) :
    Family.Hom (rebase seed first (canonical seed)) target where
  component suffix := fromRebased seed first target suffix
  natural suffix step := by
    let edge := Chain.snoc .nil step
    let source := rebase seed first (canonical seed)
    let next := target.model (suffix.snoc step)
    let read := restrictModel suffix edge next
    let early := (fromRebased seed first target suffix).comp (target.edge suffix step)
    let late := (source.edge suffix step).comp (fromRebased seed first target (suffix.snoc step))
    let before : Model.Arrow (source.model suffix) read .nil := ⟨early.map, early.strict, early.agrees⟩
    let after : Model.Arrow (source.model suffix) read .nil := ⟨late.map, late.strict, late.agrees⟩
    exact rebased_compare_unique seed first suffix read after before

/-- Completing separately through the chosen ancestor and completing
    directly give mutually inverse natural strict comparisons on all
    branches above that ancestor. The inverse laws are on diagram maps. -/
theorem compare_through_ancestor :
    let direct := rebase seed first (canonical seed)
    let through := canonical AncestorRows
    ∃ forward : Family.Hom through direct,
    ∃ backward : Family.Hom direct through,
      ∀ {terminal : StageType} (suffix : Chain a terminal),
        composeMap (forward.component suffix).map (backward.component suffix).map = identity ∧
        composeMap (backward.component suffix).map (forward.component suffix).map = identity := by
  let direct := rebase seed first (canonical seed)
  let through := canonical AncestorRows
  let forward := initialMap AncestorRows direct
  let backward := rebasedInitialMap seed first through
  refine ⟨forward, backward, ?_⟩
  intro terminal suffix
  let composite := (forward.component suffix).comp (backward.component suffix)
  let trivial := Model.Arrow.id (through.model suffix)
  have firstInv : composite.map = trivial.map :=
    (compare_unique suffix .nil (through.model suffix) composite).trans
      (compare_unique suffix .nil (through.model suffix) trivial).symm
  exact ⟨firstInv, rebased_compare_unique seed first suffix (direct.model suffix)
    ((backward.component suffix).comp (forward.component suffix)) (Model.Arrow.id _)⟩

end AncestorScope

/-- Select any rooted collection of actual histories that retains the
    parent of each included node. No data on excluded nodes are needed. -/
structure RootedSubtree (origin : StageType) where
  contains : ∀ {stage : StageType}, Chain origin stage → Prop
  hasRoot : contains (Chain.nil (original := origin))
  parent : ∀ {stage : StageType} (history : Chain origin stage) (step : Step stage),
    contains (history.snoc step) → contains history

namespace RootedSubtree

variable (tree : RootedSubtree original)

theorem ancestor (first : Chain original a) (suffix : Chain a b) :
    tree.contains (first.concat suffix) → tree.contains first := by
  induction suffix with
  | nil => exact id
  | snoc prior step ih => exact fun inside => ih (tree.parent (first.concat prior) step inside)

structure Family where
  model : ∀ {stage : StageType} (history : Chain original stage),
    tree.contains history → Model seed history
  edge : ∀ {stage : StageType} (history : Chain original stage) (step : Step stage)
    (inside : tree.contains (history.snoc step)),
    Model.Arrow (model history (tree.parent history step inside)) (model (history.snoc step) inside) (Chain.snoc .nil step)

def restrict (family : AcceptedBranchFamilies.Family seed) : Family seed tree where
  model history _ := family.model history
  edge history step _ := family.edge history step

noncomputable abbrev canonical := restrict seed tree (AcceptedBranchFamilies.canonical seed)

namespace Family

variable {seed tree}

def walk (family : Family seed tree) (first : Chain original a) :
    {terminal : StageType} → (suffix : Chain a terminal) → (inside : tree.contains (first.concat suffix)) →
      Model.Arrow (family.model first (tree.ancestor first suffix inside)) (family.model (first.concat suffix) inside) suffix
  | _, .nil, inside => Model.Arrow.id (family.model first inside)
  | _, .snoc prior step, inside =>
    (walk family first prior (tree.parent (first.concat prior) step inside)).comp
      (family.edge (first.concat prior) step inside)

structure Hom (source target : Family seed tree) where
  component : ∀ {stage : StageType} (history : Chain original stage) (inside : tree.contains history),
    Model.Arrow (source.model history inside) (target.model history inside) .nil
  natural : ∀ {stage : StageType} (history : Chain original stage) (step : Step stage)
    (inside : tree.contains (history.snoc step)),
    composeMap (source.edge history step inside).map (component (history.snoc step) inside).map =
      composeMap (component history (tree.parent history step inside)).map (target.edge history step inside).map

theorem Hom.walk_natural {source target : Family seed tree} (map : Hom source target)
    (first : Chain original a) (suffix : Chain a b) (inside : tree.contains (first.concat suffix)) :
    composeMap (source.walk first suffix inside).map (map.component (first.concat suffix) inside).map =
      composeMap (map.component first (tree.ancestor first suffix inside)).map (target.walk first suffix inside).map := by
  induction suffix with
  | nil => rfl
  | snoc prior step ih =>
    let atPrior := tree.parent (first.concat prior) step inside
    let fromPrior := (source.walk first prior atPrior).map
    let next := (target.edge (first.concat prior) step inside).map
    have branch := congrArg (composeMap fromPrior) (map.natural (first.concat prior) step inside)
    exact branch.trans (congrArg (fun factor => composeMap factor next) (ih atPrior))

end Family

/-- Initiality works on every selected subtree, including arbitrary
    branching. It only takes full target models at the selected nodes. -/
noncomputable def initialMap (target : Family seed tree) : Family.Hom (canonical seed tree) target where
  component history inside := compare history .nil (target.model history inside)
  natural history step inside := by
    let suffix := Chain.snoc .nil step
    let earlier := target.model history (tree.parent history step inside)
    let targetNow := target.model (history.snoc step) inside
    let fromCanon := (AcceptedBranchFamilies.canonical seed).edge history step
    let fromTarget := target.edge history step inside
    let left := fromCanon.comp (compare (history.snoc step) .nil targetNow)
    let right := (compare history .nil earlier).comp fromTarget
    exact (compare_unique history suffix targetNow left).trans (compare_unique history suffix targetNow right).symm

theorem initial_family (target : Family seed tree) :
    ∃ map : Family.Hom (canonical seed tree) target,
      ∀ (other : Family.Hom (canonical seed tree) target) {stage : StageType} (history : Chain original stage)
        (inside : tree.contains history), (other.component history inside).map = (map.component history inside).map :=
  ⟨initialMap seed tree target, fun other _ history inside =>
    compare_unique history .nil (target.model history inside) (other.component history inside)⟩

end RootedSubtree

namespace Pointwise

variable {root commonStage : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical}
  (common : PointwiseAppend.Program root commonStage)

/-- Attach a raw accepted program to its exact compiled ancestor. Each
    new request keeps the compiler scopes from its own branch. -/
def concat : {terminal : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical} →
    PointwiseAppend.Program commonStage terminal → PointwiseAppend.Program root terminal
  | _, .empty => common
  | _, .snoc prior request reads guards => .snoc (concat prior) request reads guards

theorem realize_concat {terminal : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical}
    (suffix : PointwiseAppend.Program commonStage terminal) :
    (concat common suffix).realize = common.realize.concat suffix.realize := by
  induction suffix with
  | empty => rfl
  | snoc prior request reads guards ih =>
    exact congrArg (fun run => Chain.snoc run (request.step reads guards)) ih

/-- Arbitrarily many written branches may extend the same accepted
    source. Each ordinary compiler replay is the certificate of that
    actual branch, in its own terminal signature. -/
theorem branch_replays {Choice : Type u}
    (terminal : Choice → Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical)
    (branches : ∀ choice, PointwiseAppend.Program commonStage (terminal choice)) :
    ∀ choice : Choice,
      (concat common (branches choice)).realize = common.realize.concat (branches choice).realize ∧
      ProfileCompiler.Independent.check (terminal choice).body sortEq Assembly.classical (terminal choice).policy =
        some (terminal choice).compiled :=
  fun choice => ⟨realize_concat common (branches choice), (concat common (branches choice)).final_replays⟩

end Pointwise

end AcceptedBranchFamilies

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
