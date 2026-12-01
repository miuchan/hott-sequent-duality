import CubicalSignatureAcceptedBranchFamilies

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open ProfileCompiler.Independent.AppendConstruction
open FiniteAppendTower (Stage Chain)
open AcceptedBranchFamilies (Model complete compare_unique)

universe m u

namespace AcceptedMergeCocones

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver

variable {origin a b terminal : StageType} {X : Diagram.{m,m,m} J} {seed : origin.Rows X}

theorem concat_assoc (early : Chain origin a) (middle : Chain a b) (late : Chain b terminal) :
    (early.concat middle).concat late = early.concat (middle.concat late) := by
  induction late with
  | nil => rfl
  | snoc prior step ih => exact congrArg (fun path => Chain.snoc path step) ih

/-- Equality of literal reducts at the ancestor also identifies
    restrictions at each prefix of that ancestor. -/
theorem reduct_along_trunk (trunk : Chain a b) (left right : Chain b terminal) {Y : Diagram.{m,m,m} J}
    (rows : terminal.Rows Y) (agree : left.reduct rows = right.reduct rows) :
    (trunk.concat left).reduct rows = (trunk.concat right).reduct rows :=
  (trunk.concat_reduct left rows).trans ((congrArg trunk.reduct agree).trans
    (trunk.concat_reduct right rows).symm)

namespace Path

variable {history : Chain origin terminal} (target : Model seed history)

/-- Re-read the same terminal model along an exact decomposition of
    its actual accepted history. The raw rows and carrier stay fixed. -/
def atCut (earlier : Chain origin a) (later : Chain a terminal)
    (occurs : earlier.concat later = history) : Model seed (earlier.concat later) where
  carrier := target.carrier
  rows := target.rows
  full := target.full
  unit := target.unit
  carries := Eq.mpr (congrArg (fun path => DemandInterpretation.Map seed (path.reduct target.rows) target.unit) occurs)
    target.carries

/-- The cocone leg at any actual prefix occurrence, strictly into the
    terminal rows restricted along its actual accepted suffix. -/
noncomputable def leg (earlier : Chain origin a) (later : Chain a terminal) (occurs : earlier.concat later = history) :
    Model.Arrow (complete seed earlier) (atCut target earlier later occurs) later :=
  AcceptedBranchFamilies.compare earlier later (atCut target earlier later occurs)

theorem leg_unique (earlier : Chain origin a) (later : Chain a terminal) (occurs : earlier.concat later = history)
    (another : Model.Arrow (complete seed earlier) (atCut target earlier later occurs) later) :
    another.map = (leg target earlier later occurs).map :=
  compare_unique earlier later (atCut target earlier later occurs) another

/-- Every accepted decomposition on a branch commutes with its
    canonical transition into the terminal target. -/
theorem leg_compose (earlier : Chain origin a) (middle : Chain a b) (later : Chain b terminal)
    (occurs : (earlier.concat middle).concat later = history) :
    composeMap ((AcceptedBranchFamilies.canonical seed).walk earlier middle).map
      (leg target (earlier.concat middle) later occurs).map =
      (leg target earlier (middle.concat later) ((concat_assoc earlier middle later).symm.trans occurs)).map := by
  let first := (AcceptedBranchFamilies.canonical seed).walk earlier middle
  let next := leg target (earlier.concat middle) later occurs
  let composite := first.comp next
  let finalCut := atCut target earlier (middle.concat later) ((concat_assoc earlier middle later).symm.trans occurs)
  let here : Model.Arrow (complete seed earlier) finalCut (middle.concat later) :=
    ⟨composite.map, composite.strict, composite.agrees⟩
  exact compare_unique earlier (middle.concat later) finalCut here

end Path

variable (ancestor : Chain origin a) (left right : Chain a terminal)

/-- A candidate shared output is already an accepted terminal model. The
    two routes are required to give the same actual ancestor rows. -/
structure CommonTarget where
  leftModel : Model seed (ancestor.concat left)
  aligned : left.reduct leftModel.rows = right.reduct leftModel.rows

namespace CommonTarget

variable {ancestor left right}
  (target : CommonTarget (seed := seed) ancestor left right)

def rightModel : Model seed (ancestor.concat right) where
  carrier := target.leftModel.carrier
  rows := target.leftModel.rows
  full := target.leftModel.full
  unit := target.leftModel.unit
  carries := (reduct_along_trunk ancestor left right target.leftModel.rows target.aligned) ▸ target.leftModel.carries

noncomputable def fromLeft := Path.leg target.leftModel ancestor left rfl
noncomputable def fromRight := Path.leg target.rightModel ancestor right rfl

/-- Both realized path cocones meet in the same strict comparison on
    the common ancestor over the originally assigned rows. -/
theorem ancestor_agrees : target.fromLeft.map = target.fromRight.map := by
  let other : Model.Arrow (complete seed ancestor) (Path.atCut target.leftModel ancestor left rfl) left :=
    ⟨target.fromRight.map, target.aligned.symm ▸ target.fromRight.strict, target.fromRight.agrees⟩
  exact (Path.leg_unique target.leftModel ancestor left rfl other).symm

/-- Agreement propagates to every common trunk prefix. The terminal
    maps are factors through the exact, separately compiled routes. -/
theorem common_prefix_agrees (earlier : Chain origin b) (trunk : Chain b a) (same : earlier.concat trunk = ancestor) :
    (Path.leg target.leftModel earlier (trunk.concat left)
      ((concat_assoc earlier trunk left).symm.trans (congrArg (fun path => path.concat left) same))).map =
    (Path.leg target.rightModel earlier (trunk.concat right)
      ((concat_assoc earlier trunk right).symm.trans (congrArg (fun path => path.concat right) same))).map := by
  cases same
  have first := Path.leg_compose target.leftModel earlier trunk left rfl
  have next := Path.leg_compose target.rightModel earlier trunk right rfl
  exact first.symm.trans ((congrArg (composeMap ((AcceptedBranchFamilies.canonical seed).walk earlier trunk).map)
    target.ancestor_agrees).trans next)

/-- A strict terminal map transports every shared-prefix cocone leg
    across the two routes, when its target has aligned reducts. -/
theorem postcompose_common_prefix {source : Model seed (ancestor.concat left)}
    (map : Model.Arrow source target.leftModel .nil)
    (earlier : Chain origin b) (trunk : Chain b a) (same : earlier.concat trunk = ancestor) :
    composeMap
      (Path.leg source earlier (trunk.concat left)
        ((concat_assoc earlier trunk left).symm.trans (congrArg (fun path => path.concat left) same))).map map.map =
    (Path.leg target.rightModel earlier (trunk.concat right)
      ((concat_assoc earlier trunk right).symm.trans (congrArg (fun path => path.concat right) same))).map := by
  let fromSource := Path.leg source earlier (trunk.concat left)
    ((concat_assoc earlier trunk left).symm.trans (congrArg (fun path => path.concat left) same))
  let occurs := (concat_assoc earlier trunk right).symm.trans (congrArg (fun path => path.concat right) same)
  let through : Model.Arrow (complete seed earlier) (Path.atCut target.rightModel earlier (trunk.concat right) occurs)
      (trunk.concat right) :=
    ⟨composeMap fromSource.map map.map,
      (reduct_along_trunk trunk left right target.leftModel.rows target.aligned) ▸
        composeRows fromSource.strict ((trunk.concat left).restrictMap map.strict),
      (congrArg (fun factor => composeMap factor map.map) fromSource.agrees).trans map.agrees⟩
  exact Path.leg_unique target.rightModel earlier (trunk.concat right) occurs through

end CommonTarget

private def identity {Y : Diagram.{m,m,m} J} : DiagramMap Y Y where
  component slot := Map.identityMap (Y.carrier slot)
  commutes _ _ := rfl

/-- If both canonical terminal completions have aligned literal
    ancestor reducts, they have unique inverse strict comparisons at
    the shared terminal certificate, over the original assigned rows. -/
theorem compare_completed_terminals
    (alignLeft : left.reduct (complete seed (ancestor.concat left)).rows =
      right.reduct (complete seed (ancestor.concat left)).rows)
    (alignRight : left.reduct (complete seed (ancestor.concat right)).rows =
      right.reduct (complete seed (ancestor.concat right)).rows) :
    let first := complete seed (ancestor.concat left)
    let next := complete seed (ancestor.concat right)
    ∃ forward : Model.Arrow first next .nil,
    ∃ backward : Model.Arrow next first .nil,
      (forward.comp backward).map = identity ∧
      (backward.comp forward).map = identity ∧
      (∀ other : Model.Arrow first next .nil, other.map = forward.map) ∧
      (∀ other : Model.Arrow next first .nil, other.map = backward.map) := by
  let leftHistory := ancestor.concat left
  let rightHistory := ancestor.concat right
  let first := complete seed leftHistory
  let next := complete seed rightHistory
  let source : CommonTarget (seed := seed) ancestor left right := ⟨first, alignLeft⟩
  let target : CommonTarget (seed := seed) ancestor right left := ⟨next, alignRight.symm⟩
  let toRight := AcceptedBranchFamilies.compare leftHistory .nil target.rightModel
  let toLeft := AcceptedBranchFamilies.compare rightHistory .nil source.rightModel
  let forward : Model.Arrow first next .nil := ⟨toRight.map, toRight.strict, toRight.agrees⟩
  let backward : Model.Arrow next first .nil := ⟨toLeft.map, toLeft.strict, toLeft.agrees⟩
  refine ⟨forward, backward, ?_, ?_, ?_, ?_⟩
  · exact (compare_unique leftHistory .nil first (forward.comp backward)).trans
      (compare_unique leftHistory .nil first (Model.Arrow.id first)).symm
  · exact (compare_unique rightHistory .nil next (backward.comp forward)).trans
      (compare_unique rightHistory .nil next (Model.Arrow.id next)).symm
  · intro other
    exact compare_unique leftHistory .nil target.rightModel ⟨other.map, other.strict, other.agrees⟩
  · intro other
    exact compare_unique rightHistory .nil source.rightModel ⟨other.map, other.strict, other.agrees⟩

section DirectedDiagram

open OrderedUnion (StageOrder)

variable {I : Type u} [StageOrder I]

/-- A diagram with actual accepted terminal certificates and an actual
    typed suffix on every comparable pair. Paths need only agree on
    their exact restrictions, so the same vertex may be approached
    through different compiler histories. -/
structure Routes (I : Type u) [StageOrder I] (origin : StageType) where
  stage : I → StageType
  history : (i : I) → Chain origin (stage i)
  suffix : ∀ {i j}, i ≤ j → Chain (stage i) (stage j)
  history_reduct : ∀ {i j} (le : i ≤ j) {Y : Diagram.{m,m,m} J} (rows : (stage j).Rows Y),
    (history i).reduct ((suffix le).reduct rows) = (history j).reduct rows
  identity_reduct : ∀ (i : I) {Y : Diagram.{m,m,m} J} (rows : (stage i).Rows Y),
    (suffix (StageOrder.refl i)).reduct rows = rows
  compose_reduct : ∀ {i j k} (first : i ≤ j) (next : j ≤ k)
    {Y : Diagram.{m,m,m} J} (rows : (stage k).Rows Y),
    (suffix first).reduct ((suffix next).reduct rows) = (suffix (StageOrder.trans first next)).reduct rows

namespace Routes

variable (system : Routes I origin) {i j k : I}

private def identity {Y : Diagram.{m,m,m} J} : DiagramMap Y Y where
  component label := Map.identityMap (Y.carrier label)
  commutes _ _ := rfl

private def rowsId {stage : StageType} {Y : Diagram.{m,m,m} J} (rows : stage.Rows Y) :
    DemandInterpretation.Map rows rows identity where
  row row := row
  input _ _ := rfl
  output _ := rfl

private def restricted (le : i ≤ j) (target : Model seed (system.history j)) : Model seed (system.history i) where
  carrier := target.carrier
  rows := (system.suffix le).reduct target.rows
  full := (system.suffix le).reduct_full target.rows target.full
  unit := target.unit
  carries := (system.history_reduct le target.rows).symm ▸ target.carries

theorem completes_into (le : i ≤ j) (target : Model seed (system.history j)) :
    ∃ map : Model.Arrow (complete seed (system.history i)) target (system.suffix le),
      ∀ other : Model.Arrow (complete seed (system.history i)) target (system.suffix le), other.map = map.map := by
  let prior := system.restricted le target
  obtain ⟨map, ⟨rows⟩, agrees, unique⟩ := (system.history i).oneShot_initial seed
    prior.rows prior.full prior.unit prior.carries
  exact ⟨⟨map, rows, agrees⟩, fun other => unique _ other.strict other.agrees⟩

noncomputable def factor (le : i ≤ j) (target : Model seed (system.history j)) :
    Model.Arrow (complete seed (system.history i)) target (system.suffix le) :=
  Classical.choice (by
    obtain ⟨factor, _⟩ := system.completes_into le target
    exact ⟨factor⟩)

theorem factor_unique (le : i ≤ j) (target : Model seed (system.history j))
    (one another : Model.Arrow (complete seed (system.history i)) target (system.suffix le)) :
    one.map = another.map := by
  obtain ⟨_, unique⟩ := system.completes_into le target
  exact (unique one).trans (unique another).symm

def compose {source : Model seed (system.history i)} {middle : Model seed (system.history j)}
    {target : Model seed (system.history k)} {first : i ≤ j} {next : j ≤ k}
    (left : Model.Arrow source middle (system.suffix first))
    (right : Model.Arrow middle target (system.suffix next)) :
    Model.Arrow source target (system.suffix (StageOrder.trans first next)) :=
  ⟨composeMap left.map right.map, (system.compose_reduct first next target.rows) ▸
    composeRows left.strict ((system.suffix first).restrictMap right.strict),
    (congrArg (fun map => composeMap map right.map) left.agrees).trans right.agrees⟩

def idAt (source : Model seed (system.history i)) : Model.Arrow source source (system.suffix (StageOrder.refl i)) :=
  ⟨identity, (system.identity_reduct i source.rows).symm ▸ rowsId source.rows, rfl⟩

variable (seed)

/-- A compatible family of full models over the given actual routes.
    Compatibility preserves the original seed and each reduct.
    Coherence is on underlying diagram maps. -/
structure Family where
  model : (i : I) → Model seed (system.history i)
  edge : ∀ {i j} (le : i ≤ j), Model.Arrow (model i) (model j) (system.suffix le)
  identity : ∀ i : I, (edge (i := i) (j := i) (StageOrder.refl i)).map = Routes.identity
  compose : ∀ {i j k} (first : i ≤ j) (next : j ≤ k),
    composeMap (edge first).map (edge next).map = (edge (StageOrder.trans first next)).map

noncomputable def canonical : Family seed system where
  model i := complete seed (system.history i)
  edge {i j} le := system.factor le (complete seed (system.history j))
  identity i := system.factor_unique (StageOrder.refl i) (complete seed (system.history i)) _ (system.idAt _)
  compose {i j k} first next := by
    let last := complete seed (system.history k)
    let middle := complete seed (system.history j)
    exact system.factor_unique (StageOrder.trans first next) last
      (system.compose (system.factor first middle) (system.factor next last)) _

namespace Family

variable {system seed}

structure Hom (source target : Family seed system) where
  component : ∀ i : I, Model.Arrow (source.model i) (target.model i) .nil
  natural : ∀ {i j} (le : i ≤ j),
    composeMap (source.edge le).map (component j).map = composeMap (component i).map (target.edge le).map

def Hom.comp {source middle target : Family seed system} (first : Hom source middle)
    (next : Hom middle target) : Hom source target where
  component i := (first.component i).comp (next.component i)
  natural {i j} le := by
    have before := congrArg (fun map => composeMap map (next.component j).map) (first.natural le)
    have after := congrArg (composeMap (first.component i).map) (next.natural le)
    exact before.trans after

end Family

/-- Relative completion is initial in the whole actual route diagram,
    with the original assigned rows fixed at every vertex. -/
noncomputable def initialMap (target : Family seed system) : Family.Hom (system.canonical seed) target where
  component i := AcceptedBranchFamilies.compare (system.history i) .nil (target.model i)
  natural {i j} le := by
    let place := target.model j
    let source := (system.canonical seed).edge le
    let through := AcceptedBranchFamilies.compare (system.history j) .nil place
    let earlier := AcceptedBranchFamilies.compare (system.history i) .nil (target.model i)
    let later := target.edge le
    let along : Model.Arrow (complete seed (system.history i)) place (system.suffix le) :=
      ⟨composeMap source.map through.map, composeRows source.strict ((system.suffix le).restrictMap through.strict),
        (congrArg (fun map => composeMap map through.map) source.agrees).trans through.agrees⟩
    let across : Model.Arrow (complete seed (system.history i)) place (system.suffix le) :=
      ⟨composeMap earlier.map later.map, composeRows earlier.strict later.strict,
        (congrArg (fun map => composeMap map later.map) earlier.agrees).trans later.agrees⟩
    exact system.factor_unique le place along across

theorem initial_family (target : Family seed system) :
    ∃ map : Family.Hom (system.canonical seed) target,
      ∀ (other : Family.Hom (system.canonical seed) target) (i : I),
        (other.component i).map = (map.component i).map :=
  ⟨system.initialMap seed target, fun other i =>
    compare_unique (system.history i) .nil (target.model i) (other.component i)⟩

variable {top : I} (above : ∀ i : I, i ≤ top)

/-- A full top model supplies a common carrier for terminal cocones,
    with literal rows restricted along the given actual routes. -/
def terminalFamily (target : Model seed (system.history top)) : Family seed system where
  model i := system.restricted (above i) target
  edge {i j} le := by
    let early := system.restricted (above i) target
    have rows := system.compose_reduct le (above j) target.rows
    exact ⟨identity, rows.symm ▸ rowsId early.rows, rfl⟩
  identity _ := rfl
  compose _ _ := rfl

theorem terminal_top_rows (target : Model seed (system.history top)) :
    ((system.terminalFamily seed above target).model top).rows = target.rows :=
  system.identity_reduct top target.rows

/-- Strict maps on the actual top presentation restrict to coherent
    maps of its whole terminal family. -/
def terminalMap {source target : Model seed (system.history top)} (map : Model.Arrow source target .nil) :
    Family.Hom (system.terminalFamily seed above source) (system.terminalFamily seed above target) where
  component i := ⟨map.map, (system.suffix (above i)).restrictMap map.strict, map.agrees⟩
  natural _ := rfl

/-- The canonical full model at a top vertex gives the strict universal
    cocone into all full top targets under the same original seed. -/
theorem terminal_cocone_initial (target : Model seed (system.history top))
    (cocone : Family.Hom (system.canonical seed) (system.terminalFamily seed above target)) :
    let completed := complete seed (system.history top)
    let cone := system.initialMap seed (system.terminalFamily seed above completed)
    ∃ factor : Model.Arrow completed target .nil,
      (∀ i : I, composeMap (cone.component i).map factor.map = (cocone.component i).map) ∧
      ∀ other : Model.Arrow completed target .nil, other.map = factor.map := by
  let completed := complete seed (system.history top)
  let cone := system.initialMap seed (system.terminalFamily seed above completed)
  obtain ⟨factor, unique⟩ := AcceptedBranchFamilies.complete_initial (system.history top) .nil target
  let lifted := cone.comp (system.terminalMap seed above factor)
  obtain ⟨_, agree⟩ := system.initial_family seed (system.terminalFamily seed above target)
  exact ⟨factor, fun i => (agree lifted i).trans (agree cocone i).symm, unique⟩

/-- A finite cover of a directed order gives a top vertex among the
    supplied certificates. It requires no further append or compilation. -/
theorem finite_top (directed : ∀ i j : I, ∃ k : I, i ≤ k ∧ j ≤ k)
    (cover : List I) (covers : ∀ i : I, i ∈ cover) : ∃ top : I, ∀ i : I, i ≤ top := by
  have upper (nodes : List I) : ∃ bound : I, ∀ i ∈ nodes, i ≤ bound := by
    induction nodes with
    | nil =>
      exact ⟨StageOrder.initial, fun _ inside => False.elim (List.not_mem_nil inside)⟩
    | cons first rest ih =>
      obtain ⟨old, coversRest⟩ := ih
      obtain ⟨next, firstLe, restLe⟩ := directed first old
      refine ⟨next, ?_⟩
      intro i present
      rcases List.mem_cons.mp present with equal | fromRest
      · exact equal.symm ▸ firstLe
      · exact StageOrder.trans (coversRest i fromRest) restLe
  obtain ⟨top, bound⟩ := upper cover
  exact ⟨top, fun i => bound i (covers i)⟩

end Routes

end DirectedDiagram

end AcceptedMergeCocones

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
