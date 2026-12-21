import CubicalSignatureDynamicDisplayedElimination
import CubicalSignatureSplitModelFibrations

namespace NatCubical.Glue.Sections.SignatureDynamicDisplayedModels

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureDynamicComputationSemantics (Model History)
open SignatureDynamicDisplayedElimination (Methods)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original last : StageType} {initial : Model original} {terminal : Model last}
  (history : History initial last terminal)

/-- Total data for induction can be presented by a strict model over
the terminal model, with a lift of the original carrier. All dependent
methods and equations will be recovered from these actual rows. -/
structure ModelOver where
  carrier : Diagram.{m,m,m} J
  rows : last.Rows carrier
  full : last.Full rows
  projection : RowImage.Strict rows terminal.rows
  seedLift : DiagramMap initial.carrier carrier
  seedOver : composeMap seedLift projection.1 = history.unit

namespace ModelOver

variable {history} (model : ModelOver history)
  (baseFull : last.Full terminal.rows) (baseSeparated : RowImage.Separated terminal.rows)

noncomputable abbrev methodsOver :=
  DisplayedMethods.OfMap.methods model.projection.2 baseFull.1.functional

theorem total_full : last.Full (model.methodsOver baseFull).totalRows :=
  ⟨DisplayedMethods.OfMap.full model.projection.2 baseFull.1.functional model.full.1,
    last.written.rows_compute_in_fibres model.projection.2 baseFull.1.functional model.full.1.functional model.full.2⟩

/-- The literal fibres of the strict projection form the motive.
The resulting methods admit exactly the input lifts represented by
rows upstairs, and the equations come from that model's actual laws. -/
noncomputable def methods : Methods history where
  motive := SplitMotive.ofMap model.projection.1
  operations := model.methodsOver baseFull
  domains := last.written.domains.method_domains_of_full (model.methodsOver baseFull)
    (DisplayedMethods.OfMap.admission_extensional model.projection.2 baseFull.1.functional)
    (model.total_full baseFull).1
  equations := (model.total_full baseFull).2
  seedLift := composeMap model.seedLift (SplitMotive.pack model.projection.1)
  seedOver := model.seedOver

structure StrictSection where
  map : RowImage.Strict terminal.rows model.rows
  projects : composeMap map.1 model.projection.1 = RowImage.identity terminal.carrier
  onSeed : composeMap history.unit map.1 = model.seedLift

namespace StrictSection

theorem ext {first next : model.StrictSection} (same : first.map = next.map) : first = next := by
  cases first
  cases next
  cases same
  rfl

end StrictSection

noncomputable def readSection (value : (model.methods baseFull).Elimination) : model.StrictSection where
  map := value.factor.strict.thenMap
    ⟨SplitMotive.unpack model.projection.1, DisplayedMethods.OfMap.unpackRows model.projection.2 baseFull.1.functional⟩
  projects := by
    apply DiagramMap.ext_components
    intro sort dim point
    exact (value.sectionValue.value point).property
  onSeed := by
    apply DiagramMap.ext_components
    intro sort dim point
    exact congrArg (fun map => ((map.component sort).apply point).2.val) value.onSeed

private noncomputable def packFactor (value : model.StrictSection) :
    History.Factor history (model.methodsOver baseFull).totalRows (model.methods baseFull).seedLift :=
  ⟨value.map.thenMap ⟨SplitMotive.pack model.projection.1,
    DisplayedMethods.OfMap.packRows model.projection.2 baseFull.1.functional model.full.1.functional⟩,
    congrArg (fun map => composeMap map (SplitMotive.pack model.projection.1)) value.onSeed⟩

noncomputable def packSection (value : model.StrictSection) : (model.methods baseFull).Elimination :=
  (model.methods baseFull).ofFactor baseFull baseSeparated (model.packFactor baseFull value)

theorem read_pack (separated : RowImage.Separated model.rows) (value : model.StrictSection) :
    model.readSection baseFull (model.packSection baseFull baseSeparated value) = value := by
  apply StrictSection.ext
  apply RowImage.Strict.ext separated
  have graph := (model.methods baseFull).sectionOf_graph baseFull baseSeparated (model.packFactor baseFull value)
  apply DiagramMap.ext_components
  intro sort dim point
  have exactPoint := congrArg (fun map => (map.component sort).apply point) graph
  exact congrArg (fun point => point.2.val) exactPoint

theorem pack_read (value : (model.methods baseFull).Elimination) :
    model.packSection baseFull baseSeparated (model.readSection baseFull value) = value :=
  (model.methods baseFull).unique baseFull baseSeparated _ _

noncomputable def solve : Option model.StrictSection :=
  ((model.methods baseFull).compile baseFull baseSeparated).map (model.readSection baseFull)

/-- The checker's dependent eliminator is exactly a strict section of
the given model projection over the prescribed seed lift. -/
theorem solve_iff : (model.solve baseFull baseSeparated).isSome ↔ Nonempty model.StrictSection := by
  constructor
  · intro found
    exact ⟨(model.solve baseFull baseSeparated).get found⟩
  · rintro ⟨sectionValue⟩
    unfold solve
    rw [Option.isSome_map]
    exact ((model.methods baseFull).compile_iff baseFull baseSeparated).mpr
      ⟨model.packSection baseFull baseSeparated sectionValue⟩

private def sectionOfFactor (factor : History.Factor history model.rows model.seedLift) : model.StrictSection where
  map := factor.strict
  onSeed := factor.onSeed
  projects := by
    let projected : History.Factor history terminal.rows history.unit :=
      ⟨factor.strict.thenMap model.projection,
        (congrArg (fun input => composeMap input model.projection.1) factor.onSeed).trans model.seedOver⟩
    let identity : History.Factor history terminal.rows history.unit := ⟨RowImage.Strict.id terminal.rows, rfl⟩
    exact congrArg (fun f : History.Factor history terminal.rows history.unit => f.strict.1)
      (history.factor_unique terminal.rows history.unit baseFull baseSeparated projected identity)

/-- The section test can be run directly in the original model over
the terminal model. It checks the fresh rows in the original model
at every append using the actual prefix factor. -/
theorem solve_native_iff (separated : RowImage.Separated model.rows) :
    (model.solve baseFull baseSeparated).isSome ↔
      (history.solve model.rows model.full separated model.seedLift).isSome := by
  rw [model.solve_iff baseFull baseSeparated, history.solve_iff model.rows model.seedLift model.full separated]
  exact ⟨fun ⟨sectionValue⟩ => ⟨⟨sectionValue.map, sectionValue.onSeed⟩⟩,
    fun ⟨factor⟩ => ⟨model.sectionOfFactor baseFull baseSeparated factor⟩⟩

theorem solve_replay (separated : RowImage.Separated model.rows) (value : model.StrictSection) :
    model.solve baseFull baseSeparated = some value := by
  unfold solve
  rw [(model.methods baseFull).compile_replay baseFull baseSeparated (model.packSection baseFull baseSeparated value)]
  exact congrArg some (model.read_pack baseFull baseSeparated separated value)

include baseFull baseSeparated in
theorem solved_unique (separated : RowImage.Separated model.rows) (first next : model.StrictSection) :
    first = next := by
  have same := (model.methods baseFull).unique baseFull baseSeparated
    (model.packSection baseFull baseSeparated first) (model.packSection baseFull baseSeparated next)
  exact (model.read_pack baseFull baseSeparated separated first).symm.trans
    ((congrArg (model.readSection baseFull) same).trans (model.read_pack baseFull baseSeparated separated next))

end ModelOver

end NatCubical.Glue.Sections.SignatureDynamicDisplayedModels
