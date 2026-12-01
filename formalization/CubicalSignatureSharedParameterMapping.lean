import CubicalSignatureAdaptiveCoverMapping

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps.SharedParameter

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows)
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {X Y Z W : Diagram.{m,m,m} J} {sig : Signature J}

/-- Each input uses a specified restriction of the output parameter.
The restriction lives in the input's actual cube degree. -/
abbrev Frame (sig : Signature J) :=
  ∀ (op : sig.Operation) (slot : (sig.head op).inputs.scope.Variable),
    CubeSub (sig.head op).cube ((sig.head op).inputs.scope.cube slot)

variable (frame : Frame sig) (source : Rows (C := C) sig X) (target : Rows (C := C) sig Y)

abbrev Entry (op : sig.Operation) (d : Nat) :=
  {entry : Tests.Entry source op d //
    ∀ slot, entry.inputs slot = (representable d).restrict entry.output (frame op slot)}

def Entry.fromOutput {op : sig.Operation} {d : Nat} (original : source.Row op)
    (parameter : (representable d).At (sig.head op).cube) : Entry frame source op d :=
  ⟨⟨original, fun slot => (representable d).restrict parameter (frame op slot), parameter⟩, fun _ => rfl⟩

theorem Entry.ext_output {op : sig.Operation} {d : Nat} {left right : Entry frame source op d}
    (original : left.val.original = right.val.original) (time : left.val.output = right.val.output) : left = right := by
  obtain ⟨⟨left, ls, timeLeft⟩, alignedLeft⟩ := left
  obtain ⟨⟨right, rs, timeRight⟩, alignedRight⟩ := right
  cases original
  cases time
  have eq : ls = rs := funext fun slot => (alignedLeft slot).trans (alignedRight slot).symm
  cases eq
  rfl

def records (d : Nat) : Rows (C := C) sig (Tests.diagram X d) where
  Row op := Entry frame source op d
  input entry slot := (Tests.records source d).input entry.val slot
  output entry := (Tests.records source d).output entry.val

variable {frame source target}

def Entry.change {op : sig.Operation} {d e : Nat} (entry : Entry frame source op e) (sub : CubeSub d e) :
    Entry frame source op d := by
  refine ⟨entry.val.change sub, ?_⟩
  intro slot
  let maps := (Tests.change X sub).component (sig.head op).sort
  let output := source.output entry.val.original
  have restricted := congrArg Prod.snd (maps.natural (output, entry.val.output) (frame op slot))
  have input := congrArg (fun time => (maps.apply ((X.carrier _).restrict output (frame op slot), time)).2)
    (entry.property slot)
  exact input.trans restricted.symm

def reindexRows {d e : Nat} (sub : CubeSub d e) :
    DemandInterpretation.Map (records frame source e) (records frame source d) (Tests.change X sub) where
  row entry := entry.change sub
  input _ _ := rfl
  output _ := rfl

def includeRows (d : Nat) : DemandInterpretation.Map (records frame source d) (Tests.records source d)
    ⟨fun i => Map.identityMap ((Tests.diagram X d).carrier i), fun _ _ => rfl⟩ where
  row := Subtype.val
  input _ _ := rfl
  output _ := rfl

private theorem zero_coordinate_unique {d : Nat} (first next : (representable 0).At d) : first = next := by
  induction first using Quot.ind with
  | mk first =>
    induction next using Quot.ind with
    | mk next => exact Quot.sound (fun name => name.elim0)

def zeroRows : DemandInterpretation.Map source (records frame source 0) (Tests.zero X) where
  row row := ⟨Tests.zeroEntry row, fun _ => zero_coordinate_unique _ _⟩
  input _ _ := rfl
  output _ := rfl

def projectionRows (d : Nat) : DemandInterpretation.Map (records frame source d) source (Tests.projection X d) where
  row entry := entry.val.original
  input _ _ := rfl
  output _ := rfl

/-- The slot restrictions jointly determine the parameter at the output. -/
def Detects (frame : Frame sig) (op : sig.Operation) (d : Nat) : Prop :=
  ∀ first next : (representable d).At (sig.head op).cube,
    (∀ slot, (representable d).restrict first (frame op slot) =
      (representable d).restrict next (frame op slot)) → first = next

theorem detects_of_split_slot {op : sig.Operation} {d : Nat}
    (slot : (sig.head op).inputs.scope.Variable)
    (sectionMap : CubeSub ((sig.head op).inputs.scope.cube slot) (sig.head op).cube)
    (split : CubeEquivalent ((frame op slot).thenDo sectionMap) CubeSub.identity) : Detects frame op d := by
  intro first next agrees
  have recover (value : (representable d).At (sig.head op).cube) :
      (representable d).restrict ((representable d).restrict value (frame op slot)) sectionMap = value :=
    ((representable d).compose value (frame op slot) sectionMap).trans
      (((representable d).congruent value split).trans ((representable d).identity value))
  exact (recover first).symm.trans
    ((congrArg (fun value => (representable d).restrict value sectionMap) (agrees slot)).trans (recover next))

theorem detects_of_functional {d : Nat} (functional : TargetEvaluation.Functional (records frame source d))
    {op : sig.Operation} (row : source.Row op) : Detects frame op d := by
  intro first next agrees
  let left := Entry.fromOutput frame source row first
  let right := Entry.fromOutput frame source row next
  have inputs : ∀ slot, (records frame source d).input left slot = (records frame source d).input right slot :=
    fun slot => Prod.ext rfl (agrees slot)
  exact congrArg Prod.snd (functional left right inputs)

theorem functional_iff {d : Nat} (functional : TargetEvaluation.Functional source) :
    TargetEvaluation.Functional (records frame source d) ↔
    ∀ op, Nonempty (source.Row op) → Detects frame op d := by
  refine ⟨fun complete _ ⟨row⟩ => detects_of_functional complete row, ?_⟩
  intro complete op left right inputs
  have carriers := functional left.val.original right.val.original (fun slot => congrArg Prod.fst (inputs slot))
  have times := complete op ⟨left.val.original⟩ left.val.output right.val.output (fun slot =>
    (left.property slot).symm.trans ((congrArg Prod.snd (inputs slot)).trans (right.property slot)))
  exact Prod.ext carriers times

theorem notFunctional_of_nullary {d : Nat} {op : sig.Operation} (row : source.Row op)
    (nullary : (sig.head op).inputs.scope.Variable → False)
    {first next : (representable d).At (sig.head op).cube} (distinct : first ≠ next) :
    ¬ TargetEvaluation.Functional (records frame source d) :=
  fun functional => distinct (detects_of_functional functional row first next (fun slot => (nullary slot).elim))

/-- A strict row map out of the test with shared parameters. -/
structure Cell (frame : Frame sig) (source : Rows (C := C) sig X) (target : Rows (C := C) sig Y) (d : Nat) where
  value : DiagramMap (Tests.diagram X d) Y
  rows : DemandInterpretation.Map (records frame source d) target value

namespace Cell

theorem ext {d : Nat} {first next : Cell frame source target d} (equal : first.value = next.value)
    (rowValues : ∀ op row, first.rows.row (op := op) row = next.rows.row (op := op) row) : first = next := by
  cases first with
  | mk first firstRows =>
    cases next with
    | mk next nextRows =>
      change first = next at equal
      subst next
      cases firstRows with
      | mk firstRows _ _ =>
        cases nextRows with
        | mk nextRows _ _ =>
          have same : @firstRows = @nextRows := funext fun op => funext (rowValues op)
          cases same
          rfl

def pull {d e : Nat} (cell : Cell frame source target d) (sub : CubeSub d e) : Cell frame source target e :=
  ⟨composeMap (Tests.change X sub) cell.value, composeRows (reindexRows sub) cell.rows⟩

theorem pull_id {d : Nat} (cell : Cell frame source target d) : cell.pull CubeSub.identity = cell := by
  apply ext
  · apply DiagramMap.ext_components
    rintro i k ⟨point, time⟩
    exact congrArg (fun time => (cell.value.component i).apply (point, time)) (by
      induction time using Quot.ind with
      | mk probe => rfl)
  · intro op row
    exact congrArg (cell.rows.row (op := op)) (Subtype.ext (Tests.Entry.change_id row.val))

theorem pull_compose {d e f : Nat} (cell : Cell frame source target d) (first : CubeSub d e) (next : CubeSub e f) :
    (cell.pull first).pull next = cell.pull (first.thenDo next) := by
  apply ext
  · apply DiagramMap.ext_components
    rintro i k ⟨point, time⟩
    exact congrArg (fun time => (cell.value.component i).apply (point, time)) (by
      induction time using Quot.ind with
      | mk probe => exact congrArg (Quot.mk _) (cube_compose first next probe).symm)
  · intro op row
    exact congrArg (cell.rows.row (op := op)) (Subtype.ext (Tests.Entry.change_compose row.val first next))

theorem pull_congr {d e : Nat} (cell : Cell frame source target d) {first next : CubeSub d e}
    (same : CubeEquivalent first next) : cell.pull first = cell.pull next := by
  apply ext
  · apply DiagramMap.ext_components
    rintro i k ⟨point, time⟩
    exact congrArg (fun time => (cell.value.component i).apply (point, time)) (by
      induction time using Quot.ind with
      | mk probe => exact Quot.sound (same.after probe))
  · intro op row
    exact congrArg (cell.rows.row (op := op)) (Subtype.ext (Tests.Entry.change_congr row.val same))

def atZero (cell : Cell frame source target 0) : CubicalMaps.Cell.Ordinary source target :=
  ⟨composeMap (Tests.zero X) cell.value, composeRows zeroRows cell.rows⟩

def constant {d : Nat} (value : CubicalMaps.Cell.Ordinary source target) : Cell frame source target d :=
  ⟨composeMap (Tests.projection X d) value.1, composeRows (projectionRows d) value.2⟩

theorem constant_atZero (cell : Cell frame source target 0) : constant cell.atZero = cell := by
  apply ext
  · apply DiagramMap.ext_components
    intro i k point
    exact congrArg (fun time => (cell.value.component i).apply (point.1, time)) (zero_coordinate_unique _ _)
  · intro op row
    exact congrArg (cell.rows.row (op := op)) (Subtype.ext (Tests.zeroEntry_original row.val))

theorem atZero_constant (value : CubicalMaps.Cell.Ordinary source target) :
    ((constant value : Cell frame source target 0)).atZero = value := by
  cases value
  rfl

def ofIndependent {d : Nat} (cell : CubicalMaps.Cell source target d) : Cell frame source target d where
  value := cell.value
  rows := composeRows (includeRows d) cell.rows

theorem ofIndependent_pull {d e : Nat} (cell : CubicalMaps.Cell source target d) (sub : CubeSub d e) :
    (ofIndependent cell : Cell frame source target d).pull sub = ofIndependent (cell.pull sub) := by
  apply ext rfl
  intros
  rfl

theorem ofIndependent_fromStrict (value : CubicalMaps.Cell.Ordinary source target) :
    (ofIndependent (CubicalMaps.Cell.fromStrict value) : Cell frame source target 0) = constant value := by
  apply ext rfl
  intros
  rfl

private def retainParameter {d : Nat} (cell : Cell frame source target d) : DiagramMap (Tests.diagram X d) (Tests.diagram Y d) where
  component i := ⟨fun point => ((cell.value.component i).apply point, point.2),
    fun point sub => Prod.ext ((cell.value.component i).natural point sub) rfl⟩
  commutes arrow point := Prod.ext (cell.value.commutes arrow point) rfl

private def retainedRows {d : Nat} (cell : Cell frame source target d) :
    DemandInterpretation.Map (records frame source d) (records frame target d) cell.retainParameter where
  row entry := Entry.fromOutput frame target (cell.rows.row entry) entry.val.output
  input entry slot := Prod.ext (cell.rows.input entry slot) (entry.property slot).symm
  output entry := Prod.ext (cell.rows.output entry) rfl

/-- Compose in a fixed cube, passing the same parameter to both maps. -/
def thenCell {rows : Rows (C := C) sig Z} {d : Nat} (first : Cell frame source target d) (next : Cell frame target rows d) :
    Cell frame source rows d :=
  ⟨composeMap first.retainParameter next.value, composeRows first.retainedRows next.rows⟩

def identity (source : Rows (C := C) sig X) (d : Nat) : Cell frame source source d :=
  constant ⟨⟨fun i => Map.identityMap (X.carrier i), fun _ _ => rfl⟩, ⟨id, fun _ _ => rfl, fun _ => rfl⟩⟩

theorem identity_then {d : Nat} (cell : Cell frame source target d) : (identity source d).thenCell cell = cell := by
  apply ext
  · apply DiagramMap.ext_components
    intros
    rfl
  · intro op row
    exact congrArg (cell.rows.row (op := op)) (Entry.ext_output frame source rfl rfl)

theorem then_identity {d : Nat} (cell : Cell frame source target d) : cell.thenCell (identity target d) = cell := by
  apply ext
  · apply DiagramMap.ext_components
    intros
    rfl
  · intros
    rfl

theorem then_assoc {rows : Rows (C := C) sig Z} {endRows : Rows (C := C) sig W} {d : Nat}
    (first : Cell frame source target d) (next : Cell frame target rows d) (last : Cell frame rows endRows d) :
    (first.thenCell next).thenCell last = first.thenCell (next.thenCell last) := by
  apply ext
  · apply DiagramMap.ext_components
    intros
    rfl
  · intros
    rfl

theorem then_pull {rows : Rows (C := C) sig Z} {d e : Nat} (first : Cell frame source target d)
    (next : Cell frame target rows d) (sub : CubeSub d e) :
    (first.thenCell next).pull sub = (first.pull sub).thenCell (next.pull sub) := by
  apply ext
  · apply DiagramMap.ext_components
    intros
    rfl
  · intro op row
    exact congrArg (next.rows.row (op := op)) (Entry.ext_output frame target rfl rfl)

end Cell

def global (frame : Frame sig) (source : Rows (C := C) sig X) (target : Rows (C := C) sig Y) : Presheaf.{m} where
  At := Cell frame source target
  restrict cell sub := cell.pull sub
  identity cell := cell.pull_id
  compose cell first next := cell.pull_compose first next
  congruent := by
    intro _ _ value _ _ same
    exact value.pull_congr same

def restrictIndependent (frame : Frame sig) (source : Rows (C := C) sig X) (target : Rows (C := C) sig Y) :
    Map (CubicalMaps.global source target) (global frame source target) where
  apply := Cell.ofIndependent
  natural cell sub := (Cell.ofIndependent_pull cell sub).symm

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps.SharedParameter
