import CubicalSignaturePointwiseAppend
import CubicalSignatureOrderedAcceptedAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open ProfileCompiler.Independent
open ProfileCompiler.Independent.AppendConstruction
open FiniteAppendTower (Stage Step Chain)

universe m

namespace AcceptedPrefixFamilies

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj}
  {sortEq : DecidableEq J.Obj} {solver : Assembly.{m}}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver

variable {original : StageType}

/-- A position in the exact compiler history. The summand on the
    right selects the newly accepted terminal scope. -/
def Position : {final : StageType} → Chain original final → Type
  | _, .nil => Unit
  | _, .snoc before _ => Position before ⊕ Unit

namespace Position

def stage : {final : StageType} → {history : Chain original final} → Position history → StageType
  | _, .nil => fun _ => original
  | _, .snoc before step => fun point =>
    match (show Position before ⊕ Unit from point) with
    | Sum.inl point => stage point
    | Sum.inr _ => step.next

def rank : {final : StageType} → {history : Chain original final} → Position history → Nat
  | _, .nil => fun _ => 0
  | _, .snoc before step => fun point =>
    match (show Position before ⊕ Unit from point) with
    | Sum.inl point => rank point
    | Sum.inr _ => (before.snoc step).length

def prefixChain : {final : StageType} → {history : Chain original final} →
    (point : Position history) → Chain original point.stage
  | _, .nil => fun _ => .nil
  | _, .snoc before step => fun point =>
    match (show Position before ⊕ Unit from point) with
    | Sum.inl point => prefixChain point
    | Sum.inr _ => before.snoc step

theorem rank_le {final : StageType} {history : Chain original final} (point : Position history) :
    point.rank ≤ history.length := by
  induction history with
  | nil => exact Nat.le_refl _
  | snoc previous step ih =>
    cases point with
    | inl earlier => exact Nat.le_trans (ih earlier) (Nat.le_succ _)
    | inr _ => exact Nat.le_refl _

theorem prefix_length {final : StageType} {history : Chain original final} (point : Position history) :
    point.prefixChain.length = point.rank := by
  induction history with
  | nil => rfl
  | snoc previous step ih => cases point with
    | inl earlier => exact ih earlier
    | inr _ => rfl

/-- The actual compiler suffix from a position to the terminal scope. -/
def toLast : {final : StageType} → {history : Chain original final} →
    (point : Position history) → Chain point.stage final
  | _, .nil => fun _ => .nil
  | _, .snoc before step => fun point =>
    match (show Position before ⊕ Unit from point) with
    | Sum.inl point => point.toLast.snoc step
    | Sum.inr _ => .nil

theorem prefix_toLast {final : StageType} {history : Chain original final} (point : Position history) :
    point.prefixChain.concat point.toLast = history := by
  induction history with
  | nil => rfl
  | snoc previous step ih =>
    cases point with
    | inl earlier => exact congrArg (fun priorChain => Chain.snoc priorChain step) (ih earlier)
    | inr _ => rfl

/-- The actual accepted subchain between two comparable positions. -/
def between : {final : StageType} → {history : Chain original final} →
    (first last : Position history) → first.rank ≤ last.rank → Chain first.stage last.stage
  | _, .nil => fun _ _ _ => .nil
  | _, .snoc before step => fun first last =>
    match (show Position before ⊕ Unit from first), (show Position before ⊕ Unit from last) with
    | Sum.inr _, Sum.inr _ => fun _ => .nil
    | Sum.inl old, Sum.inr _ => fun _ => old.toLast.snoc step
    | Sum.inr _, Sum.inl next => fun impossible =>
      False.elim (Nat.not_succ_le_self before.length (Nat.le_trans impossible next.rank_le))
    | Sum.inl old, Sum.inl next => fun le => between old next le

theorem between_self {final : StageType} {history : Chain original final} (point : Position history) :
    point.between point (Nat.le_refl _) = .nil := by
  induction history with
  | nil => rfl
  | snoc previous step ih => cases point with
    | inl earlier => exact ih earlier
    | inr _ => rfl

theorem prefix_concat {final : StageType} (history : Chain original final)
    (first last : Position history) (le : first.rank ≤ last.rank) :
    first.prefixChain.concat (first.between last le) = last.prefixChain := by
  induction history with
  | nil => rfl
  | snoc before step ih =>
    cases first with
    | inl old =>
      cases last with
      | inl next => exact ih old next le
      | inr _ => exact congrArg (fun priorChain => Chain.snoc priorChain step) old.prefix_toLast
    | inr _ =>
      cases last with
      | inr _ => rfl
      | inl next => exact False.elim (Nat.not_succ_le_self before.length (Nat.le_trans le next.rank_le))

theorem between_toLast {final : StageType} (history : Chain original final)
    (first last : Position history) (le : first.rank ≤ last.rank) :
    (first.between last le).concat last.toLast = first.toLast := by
  induction history with
  | nil => rfl
  | snoc before step ih =>
    cases first with
    | inl old =>
      cases last with
      | inl next => exact congrArg (fun priorChain => Chain.snoc priorChain step) (ih old next le)
      | inr _ => rfl
    | inr _ =>
      cases last with
      | inr _ => rfl
      | inl next => exact False.elim (Nat.not_succ_le_self before.length (Nat.le_trans le next.rank_le))

theorem between_concat {final : StageType} (history : Chain original final)
    (first middle last : Position history) (le₁ : first.rank ≤ middle.rank) (le₂ : middle.rank ≤ last.rank) :
    (first.between middle le₁).concat (middle.between last le₂) =
      first.between last (Nat.le_trans le₁ le₂) := by
  induction history with
  | nil => rfl
  | snoc before step ih =>
    cases first with
    | inr _ =>
      cases middle with
      | inl middle => exact False.elim (Nat.not_succ_le_self before.length (Nat.le_trans le₁ middle.rank_le))
      | inr _ =>
        cases last with
        | inr _ => rfl
        | inl last => exact False.elim (Nat.not_succ_le_self before.length (Nat.le_trans le₂ last.rank_le))
    | inl first =>
      cases middle with
      | inr _ =>
        cases last with
        | inr _ => rfl
        | inl last => exact False.elim (Nat.not_succ_le_self before.length (Nat.le_trans le₂ last.rank_le))
      | inl middle =>
        cases last with
        | inl last => exact ih first middle last le₁ le₂
        | inr _ =>
          exact congrArg (fun priorChain => Chain.snoc priorChain step) (between_toLast before first middle le₁)

variable {final : StageType} {history : Chain original final}
  {Y : Diagram.{m,m,m} J}

theorem reduct_prefix (first last : Position history) (le : first.rank ≤ last.rank) (target : last.stage.Rows Y) :
    first.prefixChain.reduct ((first.between last le).reduct target) = last.prefixChain.reduct target :=
  (first.prefixChain.concat_reduct (first.between last le) target).symm.trans
    (congrArg (fun chain => Chain.reduct chain target) (prefix_concat history first last le))

theorem reduct_between (first middle last : Position history) (le₁ : first.rank ≤ middle.rank)
    (le₂ : middle.rank ≤ last.rank) (target : last.stage.Rows Y) :
    (first.between middle le₁).reduct ((middle.between last le₂).reduct target) =
      (first.between last (Nat.le_trans le₁ le₂)).reduct target :=
  ((first.between middle le₁).concat_reduct (middle.between last le₂) target).symm.trans
    (congrArg (fun chain => Chain.reduct chain target) (between_concat history first middle last le₁ le₂))

theorem reduct_terminal (point : Position history) (target : final.Rows Y) :
    point.prefixChain.reduct (point.toLast.reduct target) = history.reduct target :=
  (point.prefixChain.concat_reduct point.toLast target).symm.trans
    (congrArg (fun chain => Chain.reduct chain target) point.prefix_toLast)

theorem reduct_toLast (first next : Position history) (le : first.rank ≤ next.rank) (target : final.Rows Y) :
    (first.between next le).reduct (next.toLast.reduct target) = first.toLast.reduct target :=
  ((first.between next le).concat_reduct next.toLast target).symm.trans
    (congrArg (fun chain => Chain.reduct chain target) (between_toLast history first next le))

/-- An actual earlier index law or cell side retains its observation
    and exact widened code at any later compiler prefix. -/
theorem inherited_law (first next : Position history) (le : first.rank ≤ next.rank)
    {i d} (law : first.stage.written.Law i d) :
    ∃ retained : next.stage.written.Law i d,
      next.stage.written.equation retained =
        (first.between next le).widenEquation (first.stage.written.equation law) :=
  (first.between next le).inherited_equation law

end Position

variable {final : StageType} {history : Chain original final}
  {X Y : Diagram.{m,m,m} J} (seed : original.Rows X)

private def identity {carrier : Diagram.{m,m,m} J} : DiagramMap carrier carrier where
  component i := Map.identityMap (carrier.carrier i)
  commutes _ _ := rfl

private def rowIdentity {stage : StageType} {carrier : Diagram.{m,m,m} J} (rows : stage.Rows carrier) :
    DemandInterpretation.Map rows rows identity where
  row row := row
  input _ _ := rfl
  output _ := rfl

/-- A full model of an actual compiler prefix with a strict
    interpretation of the original assigned rows. -/
structure Model (point : Position history) where
  carrier : Diagram.{m,m,m} J
  rows : point.stage.Rows carrier
  full : point.stage.Full rows
  unit : DiagramMap X carrier
  carries : DemandInterpretation.Map seed (point.prefixChain.reduct rows) unit

namespace Model

variable {seed} {a b c : Position history}

/-- The strict interpretation uses the exact accepted reduct of the
    later model. It commutes with the specified original seed maps. -/
structure Arrow (source : Model seed a) (target : Model seed b) (le : a.rank ≤ b.rank) where
  map : DiagramMap source.carrier target.carrier
  strict : DemandInterpretation.Map source.rows ((a.between b le).reduct target.rows) map
  agrees : composeMap source.unit map = target.unit

def Arrow.id (source : Model seed a) : Arrow source source (Nat.le_refl _) :=
  ⟨identity, (a.between_self.symm ▸ rowIdentity source.rows), rfl⟩

def Arrow.comp {source : Model seed a} {middle : Model seed b} {target : Model seed c}
    {first : a.rank ≤ b.rank} {next : b.rank ≤ c.rank}
    (left : Arrow source middle first) (right : Arrow middle target next) :
    Arrow source target (Nat.le_trans first next) :=
  ⟨composeMap left.map right.map,
    (a.reduct_between b c first next target.rows) ▸ composeRows left.strict ((a.between b first).restrictMap right.strict),
    (congrArg (fun map => composeMap map right.map) left.agrees).trans right.agrees⟩

end Model

/-- Complete once in the actual compiled prefix, using the exact old
    rows and empty rows at all newly introduced operations. -/
noncomputable def complete (point : Position history) : Model seed point where
  carrier := (point.prefixChain.oneShot seed).carrier
  rows := (point.prefixChain.oneShot seed).rows
  full := point.prefixChain.oneShot_full seed
  unit := point.prefixChain.oneShotUnit seed
  carries := point.prefixChain.oneShotUnitRows seed

variable {seed} {a b : Position history}

private def restrictTarget (target : Model seed b) (le : a.rank ≤ b.rank) : Model seed a where
  carrier := target.carrier
  rows := (a.between b le).reduct target.rows
  full := (a.between b le).reduct_full target.rows target.full
  unit := target.unit
  carries := (a.reduct_prefix b le target.rows).symm ▸ target.carries

/-- The completion at a prefix factors uniquely into the exact
    restriction of any later full target under the same assigned rows. -/
theorem complete_initial (target : Model seed b) (le : a.rank ≤ b.rank) :
    ∃ arrow : Model.Arrow (complete seed a) target le,
      ∀ other : Model.Arrow (complete seed a) target le, other.map = arrow.map := by
  let restricted := restrictTarget target le
  obtain ⟨map, ⟨strict⟩, agrees, unique⟩ := a.prefixChain.oneShot_initial seed
    restricted.rows restricted.full restricted.unit restricted.carries
  exact ⟨⟨map, strict, agrees⟩, fun other => unique other.map other.strict other.agrees⟩

noncomputable def comparison (target : Model seed b) (le : a.rank ≤ b.rank) :
    Model.Arrow (complete seed a) target le :=
  Classical.choice (let ⟨arrow, _⟩ := complete_initial target le; show Nonempty _ from ⟨arrow⟩)

theorem comparison_unique (target : Model seed b) (le : a.rank ≤ b.rank)
    (other : Model.Arrow (complete seed a) target le) : other.map = (comparison target le).map :=
  let ⟨_, unique⟩ := complete_initial target le
  (unique other).trans (unique (comparison target le)).symm

variable (seed)

/-- A compatible family on the actual accepted compiler prefixes.
    Each full prefix model may have its own carrier and seed map. -/
structure Family (history : Chain original final) where
  model : (point : Position history) → Model seed point
  trans : ∀ {a b : Position history} (le : a.rank ≤ b.rank), Model.Arrow (model a) (model b) le
  identity : ∀ point : Position history, (trans (a := point) (b := point) (Nat.le_refl point.rank)).map = AcceptedPrefixFamilies.identity
  compose : ∀ {a b c : Position history} (first : a.rank ≤ b.rank) (next : b.rank ≤ c.rank),
    (Model.Arrow.comp (trans first) (trans next)).map = (trans (Nat.le_trans first next)).map

variable (history)

noncomputable def canonical : Family seed history where
  model := complete seed
  trans := fun {_ b} le => comparison (complete seed b) le
  identity := fun point => (comparison_unique (complete seed point) (Nat.le_refl _) (Model.Arrow.id _)).symm
  compose := fun {_ b c} first next =>
    comparison_unique (complete seed c) (Nat.le_trans first next)
      ((comparison (complete seed b) first).comp (comparison (complete seed c) next))

namespace Family

variable {seed history}

structure Hom (source target : Family seed history) where
  component : ∀ point, Model.Arrow (source.model point) (target.model point) (Nat.le_refl _)
  natural : ∀ {a b : Position history} (le : a.rank ≤ b.rank),
    composeMap (source.trans le).map (component b).map =
      composeMap (component a).map (target.trans le).map

def Hom.comp {first middle last : Family seed history} (before : Hom first middle)
    (next : Hom middle last) : Hom first last where
  component point := (before.component point).comp (next.component point)
  natural {a b} le := by
    have left := congrArg (fun map => composeMap map (next.component b).map) (before.natural le)
    have right := congrArg (composeMap (before.component a).map) (next.natural le)
    exact left.trans right

end Family

/-- The canonical completions form an initial family. Naturality follows
    by uniqueness through the exact accepted prefix reducts. -/
noncomputable def initialMap (target : Family seed history) : Family.Hom (canonical history seed) target where
  component point := comparison (target.model point) (Nat.le_refl _)
  natural {a b} le := by
    let left := Model.Arrow.comp (comparison (complete seed b) le) (comparison (target.model b) (Nat.le_refl _))
    let right := Model.Arrow.comp (comparison (target.model a) (Nat.le_refl _)) (target.trans le)
    exact (comparison_unique (target.model b) le left).trans (comparison_unique (target.model b) le right).symm

theorem initial_family (target : Family seed history) :
    ∃ map : Family.Hom (canonical history seed) target,
      ∀ (other : Family.Hom (canonical history seed) target) (point : Position history),
        (other.component point).map = (map.component point).map :=
  ⟨initialMap history seed target, fun other point =>
    comparison_unique (target.model point) (Nat.le_refl _) (other.component point)⟩

/-- A full model of the actual terminal compiler certificate, under
    the exact original assigned rows. -/
structure Terminal where
  carrier : Diagram.{m,m,m} J
  rows : final.Rows carrier
  full : final.Full rows
  unit : DiagramMap X carrier
  carries : DemandInterpretation.Map seed (history.reduct rows) unit

namespace Terminal

variable {history seed}

private def restrict (target : Terminal history seed) (point : Position history) : Model seed point where
  carrier := target.carrier
  rows := point.toLast.reduct target.rows
  full := point.toLast.reduct_full target.rows target.full
  unit := target.unit
  carries := (point.reduct_terminal target.rows).symm ▸ target.carries

/-- Every actual terminal model restricts to a common-carrier family
    along the exact accepted chains, under the original row map. -/
def family (target : Terminal history seed) : Family seed history where
  model := target.restrict
  trans {a b} le := ⟨identity, (a.reduct_toLast b le target.rows).symm ▸ rowIdentity (a.toLast.reduct target.rows), rfl⟩
  identity _ := rfl
  compose _ _ := rfl

structure Arrow (source target : Terminal history seed) where
  map : DiagramMap source.carrier target.carrier
  strict : DemandInterpretation.Map source.rows target.rows map
  agrees : composeMap source.unit map = target.unit

def Arrow.identity (source : Terminal history seed) : Arrow source source :=
  ⟨AcceptedPrefixFamilies.identity, rowIdentity source.rows, rfl⟩

def Arrow.comp {source middle target : Terminal history seed} (first : Arrow source middle) (next : Arrow middle target) :
    Arrow source target :=
  ⟨composeMap first.map next.map, composeRows first.strict next.strict,
    (congrArg (fun map => composeMap map next.map) first.agrees).trans next.agrees⟩

def restrictMap {source target : Terminal history seed} (arrow : Arrow source target) :
    Family.Hom source.family target.family where
  component point := ⟨arrow.map, point.between_self.symm ▸ point.toLast.restrictMap arrow.strict, arrow.agrees⟩
  natural _ := rfl

def Initial (source : Terminal history seed) : Prop :=
  ∀ target : Terminal history seed, ∃ arrow : Arrow source target,
    ∀ other : Arrow source target, other.map = arrow.map

theorem Initial.unique_maps {source target : Terminal history seed} (initial : source.Initial)
    (first next : Arrow source target) : first.map = next.map := by
  obtain ⟨_, unique⟩ := initial target
  exact (unique first).trans (unique next).symm

end Terminal

/-- The direct relative free model in the actual terminal presentation. -/
noncomputable def direct : Terminal history seed where
  carrier := (history.oneShot seed).carrier
  rows := (history.oneShot seed).rows
  full := history.oneShot_full seed
  unit := history.oneShotUnit seed
  carries := history.oneShotUnitRows seed

theorem direct_initial : (direct history seed).Initial := by
  intro target
  obtain ⟨map, ⟨strict⟩, agrees, unique⟩ := history.oneShot_initial seed target.rows target.full target.unit target.carries
  exact ⟨⟨map, strict, agrees⟩, fun other => unique _ other.strict other.agrees⟩

/-- Every compatible cocone into an actual full terminal target under
    the seed factors through the direct completion. All components
    factor strictly along their own actual prefix reducts. -/
theorem terminal_cocone_initial (target : Terminal history seed)
    (cocone : Family.Hom (canonical history seed) target.family) :
    ∃ lift : Terminal.Arrow (direct history seed) target,
      (∀ point : Position history,
        composeMap ((initialMap history seed (direct history seed).family).component point).map lift.map =
          (cocone.component point).map) ∧
      ∀ other : Terminal.Arrow (direct history seed) target, other.map = lift.map := by
  obtain ⟨lift, unique⟩ := direct_initial history seed target
  let composition := (initialMap history seed (direct history seed).family).comp (Terminal.restrictMap lift)
  obtain ⟨_, atPrefix⟩ := initial_family history seed target.family
  exact ⟨lift, fun point => (atPrefix composition point).trans (atPrefix cocone point).symm, unique⟩

/-- Complete in the actual chosen prefix, then in the actual compiled
    terminal presentation, putting the prefix's real rows in the seed. -/
noncomputable def splitCompletion (point : Position history) : Terminal history seed := by
  let middle := complete seed point
  let later := point.toLast.oneShot middle.rows
  let intoLater := point.toLast.oneShotUnit middle.rows
  let carriesLater := point.toLast.oneShotUnitRows middle.rows
  exact {
    carrier := later.carrier
    rows := later.rows
    full := point.toLast.oneShot_full middle.rows
    unit := composeMap middle.unit intoLater
    carries := (point.reduct_terminal later.rows) ▸
      composeRows middle.carries (point.prefixChain.restrictMap carriesLater)
  }

/-- Completing on either side of an arbitrary exact split preserves
    the relative universal property over the original assignment. -/
theorem split_initial (point : Position history) : (splitCompletion history seed point).Initial := by
  intro target
  let restricted := target.restrict point
  let middle := complete seed point
  obtain ⟨prefixMap, ⟨prefixRows⟩, prefixAgrees, prefixUnique⟩ := point.prefixChain.oneShot_initial seed
    restricted.rows restricted.full restricted.unit restricted.carries
  obtain ⟨lift, ⟨strict⟩, agrees, unique⟩ := point.toLast.oneShot_initial middle.rows target.rows target.full prefixMap prefixRows
  refine ⟨⟨lift, strict, (congrArg (composeMap middle.unit) agrees).trans prefixAgrees⟩, ?_⟩
  intro other
  let otherPrior := composeMap (point.toLast.oneShotUnit middle.rows) other.map
  let otherRows := composeRows (point.toLast.oneShotUnitRows middle.rows) (point.toLast.restrictMap other.strict)
  have same : composeMap middle.unit otherPrior = restricted.unit := other.agrees
  exact unique other.map other.strict (prefixUnique otherPrior otherRows same)

theorem compare_split (point : Position history) :
    let split := splitCompletion history seed point
    let single := direct history seed
    ∃ forward : Terminal.Arrow split single,
    ∃ backward : Terminal.Arrow single split,
      (forward.comp backward).map = (Terminal.Arrow.identity split).map ∧
      (backward.comp forward).map = (Terminal.Arrow.identity single).map ∧
      (∀ map : Terminal.Arrow split single, map.map = forward.map) ∧
      (∀ map : Terminal.Arrow single split, map.map = backward.map) := by
  let split := splitCompletion history seed point
  let single := direct history seed
  have first := split_initial history seed point
  have next := direct_initial history seed
  obtain ⟨forward, forwardUnique⟩ := first single
  obtain ⟨backward, backwardUnique⟩ := next split
  exact ⟨forward, backward, first.unique_maps _ _, next.unique_maps _ _, forwardUnique, backwardUnique⟩

/-- The ordered one-step bridge can be applied after any actual finite
    compiler prefix. Its terminal map carries the original assignment
    through the already completed prefix. -/
theorem factor_through_ordered_last {before : StageType} (earlier : Chain original before) (step : Step before)
    (target : Terminal (earlier.snoc step) seed) :
    let middle := earlier.oneShot seed
    let ordered := OrderedAcceptedAppend.unionModel step middle.rows
    ∃ prefixMap : DiagramMap middle.carrier target.carrier,
      Nonempty (DemandInterpretation.Map middle.rows (step.reduct target.rows) prefixMap) ∧
      composeMap (earlier.oneShotUnit seed) prefixMap = target.unit ∧
      ∃ lift : DiagramMap ordered.carrier target.carrier,
        Nonempty (DemandInterpretation.Map ordered.rows (OrderedAcceptedAppend.joinedRows step target.rows) lift) ∧
        composeMap (composeMap (earlier.oneShotUnit seed) ordered.unit) lift = target.unit ∧
        ∀ other, DemandInterpretation.Map ordered.rows (OrderedAcceptedAppend.joinedRows step target.rows) other →
          composeMap ordered.unit other = prefixMap → other = lift := by
  obtain ⟨prefixMap, ⟨carry⟩, prefixAgrees, _⟩ := earlier.oneShot_initial seed (step.reduct target.rows)
    (step.reduct_full target.rows target.full) target.unit target.carries
  obtain ⟨lift, strict, agrees, unique⟩ := OrderedAcceptedAppend.initial_into_joined step
    (earlier.oneShot seed).rows target.rows target.full prefixMap carry
  exact ⟨prefixMap, ⟨carry⟩, prefixAgrees, lift, strict,
    (congrArg (composeMap (earlier.oneShotUnit seed)) agrees).trans prefixAgrees, unique⟩

namespace Pointwise

variable {start terminal : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical}
  (program : PointwiseAppend.Program start terminal)

theorem prefix_replays (point : Position program.realize) :
    ProfileCompiler.Independent.check point.stage.body sortEq Assembly.classical point.stage.policy = some point.stage.compiled :=
  point.stage.replays Assembly.classical_complete

/-- A written pointwise append program gives an actual initial family
    at all its compiler prefixes, using any original assigned rows. -/
theorem replay_and_initiality (originalRows : start.Rows X) (target : Family originalRows program.realize) :
    (∀ point : Position program.realize,
      ProfileCompiler.Independent.check point.stage.body sortEq Assembly.classical point.stage.policy = some point.stage.compiled) ∧
    ∃ map : Family.Hom (canonical program.realize originalRows) target,
      ∀ (other : Family.Hom (canonical program.realize originalRows) target) (point : Position program.realize),
        (other.component point).map = (map.component point).map :=
  ⟨prefix_replays program, initial_family program.realize originalRows target⟩

end Pointwise

end AcceptedPrefixFamilies

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
