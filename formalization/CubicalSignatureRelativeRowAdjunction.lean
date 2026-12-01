import CubicalSignatureFiniteRelativeChains

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open LedgerIteration ConstructorCharts ScheduledTarget

universe m

namespace RowImage

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
  {X Y Z : Diagram.{m,m,m} J}

abbrev Rows (R : SupportBoundRowChain.{m,m,m,m,m,m,m} C) (X : Diagram.{m,m,m} J) :=
  DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X

/-- Functionality determines an output. Separation additionally
    determines the row used at that tuple of inputs. -/
def Separated (records : Rows R X) : Prop :=
  ∀ {op} (first next : records.Row op),
    (∀ slot, records.input first slot = records.input next slot) → first = next

def identity (X : Diagram.{m,m,m} J) : DiagramMap X X where
  component sort := Map.identityMap (X.carrier sort)
  commutes _ _ := rfl

/-- A strict map includes the actual row function. -/
abbrev Strict (first : Rows R X) (next : Rows R Y) :=
  (map : DiagramMap X Y) × DemandInterpretation.Map first next map

namespace Strict

def id (records : Rows R X) : Strict records records :=
  ⟨identity X, ⟨fun row => row, fun _ _ => rfl, fun _ => rfl⟩⟩

def thenMap {first : Rows R X} {middle : Rows R Y} {last : Rows R Z}
    (one : Strict first middle) (two : Strict middle last) : Strict first last :=
  ⟨composeMap one.1 two.1, composeRows one.2 two.2⟩

theorem row_ext {first : Rows R X} {next : Rows R Y} {map : DiagramMap X Y}
    {one two : DemandInterpretation.Map first next map}
    (same : ∀ op (row : first.Row op), one.row row = two.row row) : one = two := by
  cases one with
  | mk one oneInput oneOutput =>
    cases two with
    | mk two twoInput twoOutput =>
      have agrees : @one = @two := funext fun op => funext (same op)
      cases agrees
      rfl

private theorem map_unique {first : Rows R X} {next : Rows R Y}
    (separates : Separated next) {map : DiagramMap X Y}
    (one two : DemandInterpretation.Map first next map) : one = two :=
  row_ext (fun _ entry => separates _ _
    (fun slot => (one.input entry slot).trans (two.input entry slot).symm))

theorem ext {first : Rows R X} {next : Rows R Y} (separates : Separated next)
    {one two : Strict first next} (same : one.1 = two.1) : one = two := by
  rcases one with ⟨map, one⟩
  rcases two with ⟨other, two⟩
  change map = other at same
  subst other
  exact congrArg (Sigma.mk map) (map_unique separates one two)

end Strict

variable (records : Rows R X)

private def Realized (op : R.Operation) :=
  {input : (R.scopeOf op).Env X // ∃ row : records.Row op, ∀ slot, records.input row slot = input slot}

/-- Use the actual image of the input map as the row table. No
    uninhabited tuples and no additional constructor rows are added. -/
noncomputable def image : Rows R X where
  Row := Realized records
  input row slot := row.val slot
  output row := records.output (Classical.choose row.property)

theorem image_separated : Separated (image records) := by
  intro op first next same
  exact Subtype.ext (funext same)

noncomputable def rep : Strict (image records) records :=
  ⟨identity X, {
    row entry := Classical.choose entry.property
    input entry slot := Classical.choose_spec entry.property slot
    output _ := rfl }⟩

noncomputable def project (functional : TargetEvaluation.Functional records) : Strict records (image records) :=
  ⟨identity X, {
    row entry := ⟨fun slot => records.input entry slot, ⟨entry, fun _ => rfl⟩⟩
    input _ _ := rfl
    output entry := functional _ _ (Classical.choose_spec (show ∃ row, ∀ slot,
      records.input row slot = records.input entry slot from ⟨entry, fun _ => rfl⟩)) }⟩

theorem project_eq_iff (functional : TargetEvaluation.Functional records)
    {op} (first next : records.Row op) :
    (project records functional).2.row first = (project records functional).2.row next ↔
      ∀ slot, records.input first slot = records.input next slot :=
  ⟨fun same slot => congrArg (fun row => (image records).input row slot) same,
    fun same => image_separated records _ _ same⟩

/-- A selected representative projects back to its exact row in
    the image, including both inputs and output. -/
theorem rep_project (functional : TargetEvaluation.Functional records) :
    (rep records).thenMap (project records functional) = Strict.id (image records) :=
  Strict.ext (image_separated records) rfl

theorem full {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    (actual : FullTarget records templates) : FullTarget (image records) templates := by
  refine ⟨fun one two same => congrArg (image records).output (image_separated records one two same), ?_, ?_⟩
  · intro op input guards
    obtain ⟨row, atInputs⟩ := actual.eligible input fun check =>
      DemandTest.holds_map (rep records).2 (guards check)
    exact ⟨(project records actual.functional).2.row row, atInputs⟩
  · intro op row check
    let prior := (rep records).2.row row
    have same : (fun slot => records.input prior slot) = (fun slot => (image records).input row slot) :=
      funext ((rep records).2.input row)
    exact same ▸ DemandTest.holds_map (project records actual.functional).2 (actual.reverse prior check)

theorem laws {sig : Signature J} {first : Rows (sig.profile C) X}
    (written : Signature.Presentation sig) (functional : TargetEvaluation.Functional first)
    (actual : written.RowsCompute first) : written.RowsCompute (image first) := by
  intro i d law selected row
  let prior := (rep first).2.row row
  have same : (fun slot => first.input prior slot) = (fun slot => (image first).input row slot) :=
    funext ((rep first).2.input row)
  exact same ▸ (actual law prior).map (project first functional).2

/-- Because targets are separated, every actual row map into them
    factors through the input image with exactly the same carrier map. -/
noncomputable def descend {target : Rows R Y} (maps : Strict records target) : Strict (image records) target :=
  (rep records).thenMap maps

theorem descend_factor {target : Rows R Y} (separates : Separated target)
    (functional : TargetEvaluation.Functional records) (maps : Strict records target) :
    (project records functional).thenMap (descend records maps) = maps :=
  Strict.ext separates rfl

/-- Double every row by an unobservable tag, leaving all its inputs
    and output untouched. -/
def duplicates : Rows R X where
  Row op := records.Row op × Bool
  input row slot := records.input row.1 slot
  output row := records.output row.1

def tag (choose : R.Operation → Bool) : Strict records (duplicates records) :=
  ⟨identity X, {
    row {op} row := ⟨row, choose op⟩
    input _ _ := rfl
    output _ := rfl }⟩

def forgetTag : Strict (duplicates records) records :=
  ⟨identity X, ⟨fun row => row.1, fun _ _ => rfl, fun _ => rfl⟩⟩

theorem duplicates_full {templates : ReverseTemplates.{m,m,m,m,m,m,m,m} R}
    (actual : FullTarget records templates) : FullTarget (duplicates records) templates := by
  refine ⟨fun one two => actual.functional one.1 two.1, ?_, ?_⟩
  · intro op input guards
    obtain ⟨row, exactInputs⟩ := actual.eligible input fun check =>
      DemandTest.holds_map (forgetTag records).2 (guards check)
    exact ⟨⟨row,false⟩, exactInputs⟩
  · intro op row check
    exact DemandTest.holds_map (tag records (fun _ => false)).2 (actual.reverse row.1 check)

theorem duplicates_laws {sig : Signature J} {first : Rows (sig.profile C) X}
    (written : Signature.Presentation sig) (actual : written.RowsCompute first) :
    written.RowsCompute (duplicates first) := by
  intro i d law selected row
  exact (actual law row.1).map (tag first (fun _ => false)).2

end RowImage

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope.RelativeCompilation.History

open Signature RowImage AppendConstruction
open LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {earlier terminal : StageType} {X Y Z : Diagram.{m,m,m} J}

private theorem chain_separated (chain : AdaptiveSequential.Chain earlier terminal) (target : terminal.Rows Y)
    (separates : Separated target) : Separated (chain.reduct target) := by
  induction chain with
  | nil => exact separates
  | snoc before step ih =>
    apply ih (step.reduct target)
    intro op one next same
    exact separates one next same

private theorem chain_restrict_ext (chain : AdaptiveSequential.Chain earlier terminal)
    {first : terminal.Rows X} {next : terminal.Rows Y} {map : DiagramMap X Y}
    (one two : DemandInterpretation.Map first next map)
    (agrees : ∀ op : earlier.signature.Operation, ∀ row : first.Row (chain.embedOperation op),
      one.row row = two.row row) : chain.restrictMap one = chain.restrictMap two := by
  induction chain with
  | nil => exact Strict.row_ext agrees
  | snoc before step ih =>
    exact ih (step.restrictMap one) (step.restrictMap two) agrees

namespace StrictAdjunction

variable (history : History earlier terminal) (seed : earlier.Rows X)

set_option hygiene false in
local notation "Route" => history.semantic
set_option hygiene false in
local notation "FreeModel" => (Route).oneShot seed

noncomputable def freeRows : terminal.Rows (FreeModel).carrier := RowImage.image (FreeModel).rows

theorem freeSeparated : Separated (freeRows history seed) :=
  RowImage.image_separated (FreeModel).rows

theorem freeFull : terminal.Full (freeRows history seed) := by
  have full := (Route).oneShot_full seed
  exact ⟨RowImage.full (FreeModel).rows full.1, RowImage.laws terminal.written full.1.functional full.2⟩

noncomputable def reductMap {first : terminal.Rows Y} {next : terminal.Rows Z}
    (maps : Strict first next) : Strict ((Route).reduct first) ((Route).reduct next) :=
  ⟨maps.1, (Route).restrictMap maps.2⟩

theorem reductSeparated (target : terminal.Rows Y) (separates : Separated target) :
    Separated ((Route).reduct target) :=
  chain_separated (Route) target separates

private noncomputable def projection : Strict (FreeModel).rows (freeRows history seed) :=
  RowImage.project (FreeModel).rows ((Route).oneShot_full seed).1.functional

/-- The strict unit inserts the actual seed rows, then retains their
    complete input tuples in the image. -/
noncomputable def unit : Strict seed ((Route).reduct (freeRows history seed)) :=
  Strict.thenMap ⟨(Route).oneShotUnit seed, (Route).oneShotUnitRows seed⟩
    (reductMap history (projection history seed))

theorem unit_carrier : (unit history seed).1 = (Route).oneShotUnit seed := rfl

noncomputable def restrict {target : terminal.Rows Y} (maps : Strict (freeRows history seed) target) :
    Strict seed ((Route).reduct target) :=
  (unit history seed).thenMap (reductMap history maps)

theorem restrict_unique {target : terminal.Rows Y} (full : terminal.Full target) (separates : Separated target)
    {first next : Strict (freeRows history seed) target}
    (same : restrict history seed first = restrict history seed next) : first = next := by
  have agreement := congrArg Sigma.fst same
  change composeMap ((Route).oneShotUnit seed) first.1 = composeMap ((Route).oneShotUnit seed) next.1 at agreement
  obtain ⟨_, _, _, unique⟩ := (Route).oneShot_initial seed target full _ (restrict history seed next).2
  exact Strict.ext separates
    ((unique _ ((projection history seed).thenMap first).2 agreement).trans
      (unique _ ((projection history seed).thenMap next).2 rfl).symm)

theorem restrict_onto {target : terminal.Rows Y} (full : terminal.Full target) (separates : Separated target)
    (seedMap : Strict seed ((Route).reduct target)) :
    ∃ maps : Strict (freeRows history seed) target, restrict history seed maps = seedMap := by
  obtain ⟨map, ⟨rows⟩, factors, _⟩ := (Route).oneShot_initial seed target full seedMap.1 seedMap.2
  let strict : Strict (freeRows history seed) target := RowImage.descend (FreeModel).rows ⟨map, rows⟩
  exact ⟨strict, Strict.ext (reductSeparated history target separates) factors⟩

/-- The universal property on strict maps includes the actual chosen
    row function in both Hom types. -/
structure HomBijection (target : terminal.Rows Y) where
  left : Strict (freeRows history seed) target → Strict seed ((Route).reduct target)
  right : Strict seed ((Route).reduct target) → Strict (freeRows history seed) target
  right_left : ∀ map, right (left map) = map
  left_right : ∀ map, left (right map) = map

noncomputable def homBijection {target : terminal.Rows Y} (full : terminal.Full target) (separates : Separated target) :
    HomBijection history seed target where
  left := restrict history seed
  right seedMap := Classical.choose (restrict_onto history seed full separates seedMap)
  right_left maps := restrict_unique history seed full separates
    (Classical.choose_spec (restrict_onto history seed full separates (restrict history seed maps)))
  left_right seedMap := Classical.choose_spec (restrict_onto history seed full separates seedMap)

theorem reductFull {target : terminal.Rows Y} (full : terminal.Full target) :
    earlier.Full ((Route).reduct target) :=
  history.reduct_full target full

theorem reduct_id (target : terminal.Rows Y) (separates : Separated target) :
    reductMap history (Strict.id target) = Strict.id ((Route).reduct target) :=
  Strict.ext (reductSeparated history target separates) rfl

theorem reduct_comp {source : terminal.Rows X} {middle : terminal.Rows Y} {target : terminal.Rows Z}
    (separates : Separated target) (first : Strict source middle) (next : Strict middle target) :
    reductMap history (first.thenMap next) = (reductMap history first).thenMap (reductMap history next) :=
  Strict.ext (reductSeparated history target separates) rfl

/-- Extend a strict seed map through the free row-image models. -/
noncomputable def freeMap {next : earlier.Rows Y} (maps : Strict seed next) :
    Strict (freeRows history seed) (freeRows history next) :=
  (homBijection history seed (freeFull history next) (freeSeparated history next)).right
    (maps.thenMap (unit history next))

theorem freeMap_unit {next : earlier.Rows Y} (maps : Strict seed next) :
    restrict history seed (freeMap history seed maps) = maps.thenMap (unit history next) :=
  (homBijection history seed (freeFull history next) (freeSeparated history next)).left_right _

/-- Naturality in the full target concerns complete strict maps,
    including their row functions. -/
theorem naturalTarget {middle : terminal.Rows Y} {target : terminal.Rows Z}
    (separates : Separated target) (first : Strict (freeRows history seed) middle) (next : Strict middle target) :
    restrict history seed (first.thenMap next) = (restrict history seed first).thenMap (reductMap history next) :=
  Strict.ext (reductSeparated history target separates) rfl

theorem naturalSeed {next : earlier.Rows Y} {target : terminal.Rows Z} (separates : Separated target)
    (maps : Strict seed next) (targetMap : Strict (freeRows history next) target) :
    restrict history seed ((freeMap history seed maps).thenMap targetMap) =
      maps.thenMap (restrict history next targetMap) := by
  apply Strict.ext (reductSeparated history target separates)
  exact congrArg (fun map => composeMap map targetMap.1)
    (congrArg Sigma.fst (freeMap_unit history seed maps))

theorem free_id :
    freeMap history seed (Strict.id seed) = Strict.id (freeRows history seed) := by
  apply restrict_unique history seed (freeFull history seed) (freeSeparated history seed)
  rw [freeMap_unit]
  exact Strict.ext (reductSeparated history _ (freeSeparated history seed)) rfl

theorem free_comp {middle : earlier.Rows Y} {target : earlier.Rows Z}
    (first : Strict seed middle) (next : Strict middle target) :
    freeMap history seed (first.thenMap next) =
      (freeMap history seed first).thenMap (freeMap history middle next) := by
  apply restrict_unique history seed (freeFull history target) (freeSeparated history target)
  rw [freeMap_unit, naturalSeed history seed (freeSeparated history target), freeMap_unit]
  rfl

/-- As soon as the widened model has an actual row at a new operation,
    the unreduced free row table does not give strict uniqueness against
    all full targets. The two witnesses agree on the literal seed
    including its row functions, yet differ at that new row. -/
theorem duplicate_obstruction {op : terminal.signature.Operation}
    (fresh : (Route).origin op = none) (row : (FreeModel).rows.Row op) :
    let target := RowImage.duplicates (FreeModel).rows
    let originalUnit : Strict seed ((Route).reduct (FreeModel).rows) :=
      ⟨(Route).oneShotUnit seed, (Route).oneShotUnitRows seed⟩
    terminal.Full target ∧
      ∃ one two : Strict (FreeModel).rows target,
        one ≠ two ∧ one.1 = two.1 ∧
          originalUnit.thenMap (reductMap history one) = originalUnit.thenMap (reductMap history two) := by
  let records := (FreeModel).rows
  let full := (Route).oneShot_full seed
  let one := RowImage.tag records (fun _ => false)
  let two := RowImage.tag records (fun op => ((Route).origin op).isNone)
  have inequivalent : one ≠ two := by
    intro same
    have mark := congrArg
      (fun f : Strict records (RowImage.duplicates records) => (f.2.row row).2) same
    change false = ((Route).origin op).isNone at mark
    rw [fresh] at mark
    cases mark
  have prior : (Route).restrictMap one.2 = (Route).restrictMap two.2 := by
    apply chain_restrict_ext (Route)
    intro inherited entry
    change (entry,false) = (entry,((Route).origin ((Route).embedOperation inherited)).isNone)
    rw [(Route).origin_embed inherited]
    rfl
  refine ⟨⟨RowImage.duplicates_full records full.1, RowImage.duplicates_laws terminal.written full.2⟩,
    one, two, inequivalent, rfl, ?_⟩
  let originalUnit : Strict seed ((Route).reduct records) :=
    ⟨(Route).oneShotUnit seed, (Route).oneShotUnitRows seed⟩
  exact congrArg (fun proof => originalUnit.thenMap (⟨RowImage.identity _, proof⟩ :
    Strict ((Route).reduct records) ((Route).reduct (RowImage.duplicates records)))) prior

end StrictAdjunction

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope.RelativeCompilation.History
