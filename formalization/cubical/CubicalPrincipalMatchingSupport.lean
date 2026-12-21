import CubicalPrincipalMatchingColimit

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)

universe u v w z o s r

variable {S : DirectedStages.{z}} {J : SortCategory.{u,v}}

namespace DirectedStages

/-- The stage poset can collect the witnesses indexed by this support type. -/
def HasCommonBound (S : DirectedStages.{z}) (Support : Type s) : Prop :=
  ∀ witnesses : Support → S.Stage, ∃ common, ∀ part, S.reaches (witnesses part) common

theorem finite_bound (S : DirectedStages.{z}) (count : Nat) : S.HasCommonBound (Fin count) := by
  induction count with
  | zero =>
    intro stages
    exact ⟨S.start, fun part => Fin.elim0 part⟩
  | succ count ih =>
    intro stages
    obtain ⟨tail, afterTail⟩ := ih fun part => stages part.succ
    obtain ⟨common, afterFirst, afterRest⟩ := S.upper (stages 0) tail
    exact ⟨common, fun part => Fin.cases afterFirst
      (fun tailPart => S.trans (afterTail tailPart) afterRest) part⟩

theorem natural_has_no_countable_bound : ¬ natural.HasCommonBound Nat := by
  intro bounded
  obtain ⟨common, after⟩ := bounded id
  change Nat at common
  exact (Nat.not_succ_le_self common) (after (common + 1))

end DirectedStages

namespace DiagramChain

variable (C : DiagramChain.{u,v,w,z} S J)

/-- An actual representative, with the chosen stage as data. -/
structure Representative {i d} (value : (C.colimit.carrier i).At d) where
  stage : S.Stage
  entry : ((C.stage stage).carrier i).At d
  represents : ((C.inclusion stage).component i).apply entry = value

theorem representative_exists {i d} (value : (C.colimit.carrier i).At d) :
    Nonempty (C.Representative value) := by
  obtain ⟨stage, entry, represents⟩ := C.represented value
  exact ⟨⟨stage, entry, represents⟩⟩

theorem lift_with_witnesses {Support : Type s} (bounded : S.HasCommonBound Support)
    (sortAt : Support → J.Obj) (cubeAt : Support → Nat)
    (values : ∀ part, (C.colimit.carrier (sortAt part)).At (cubeAt part))
    (witnesses : ∀ part, C.Representative (values part)) :
    ∃ common, ∃ originals : ∀ part, ((C.stage common).carrier (sortAt part)).At (cubeAt part),
      ∀ part, ((C.inclusion common).component (sortAt part)).apply (originals part) = values part := by
  obtain ⟨common, after⟩ := bounded (fun part => (witnesses part).stage)
  obtain ⟨originals, represents⟩ := C.lift_supported sortAt cubeAt values
    (fun part => (witnesses part).stage) (fun part => (witnesses part).entry)
    (fun part => (witnesses part).represents) after
  exact ⟨common, originals, represents⟩

/-- Choice is used to select representatives for an arbitrary support, before applying its bound. -/
theorem lift_bounded {Support : Type s} (bounded : S.HasCommonBound Support)
    (sortAt : Support → J.Obj) (cubeAt : Support → Nat)
    (values : ∀ part, (C.colimit.carrier (sortAt part)).At (cubeAt part)) :
    ∃ common, ∃ originals : ∀ part, ((C.stage common).carrier (sortAt part)).At (cubeAt part),
      ∀ part, ((C.inclusion common).component (sortAt part)).apply (originals part) = values part :=
  C.lift_with_witnesses bounded sortAt cubeAt values
    (fun part => Classical.choice (C.representative_exists (values part)))

/-- Equality of two stage values is witnessed at one later stage. -/
structure EqualityWitness {a b i d} (left : ((C.stage a).carrier i).At d)
    (right : ((C.stage b).carrier i).At d) where
  stage : S.Stage
  fromLeft : S.reaches a stage
  fromRight : S.reaches b stage
  equal : C.move fromLeft left = C.move fromRight right

theorem equality_witness_exists {a b i d} {left : ((C.stage a).carrier i).At d}
    {right : ((C.stage b).carrier i).At d}
    (same : ((C.inclusion a).component i).apply left = ((C.inclusion b).component i).apply right) :
    Nonempty (C.EqualityWitness left right) := by
  obtain ⟨stage, fromLeft, fromRight, equal⟩ := (C.include_equal_iff left right).mp same
  exact ⟨⟨stage, fromLeft, fromRight, equal⟩⟩

/-- An explicit common bound suffices even when the support type has no
    bound principle for arbitrary assignments of stages. -/
theorem equal_at_bound {Support : Type s}
    {a b common : S.Stage} (sortAt : Support → J.Obj) (cubeAt : Support → Nat)
    (left : ∀ part, ((C.stage a).carrier (sortAt part)).At (cubeAt part))
    (right : ∀ part, ((C.stage b).carrier (sortAt part)).At (cubeAt part))
    (witnesses : ∀ part, C.EqualityWitness (left part) (right part))
    (first : S.reaches a common) (second : S.reaches b common)
    (after : ∀ part, S.reaches (witnesses part).stage common) :
    ∀ part, C.move first (left part) = C.move second (right part) :=
  fun part => C.equality_moves (witnesses part).fromLeft (witnesses part).fromRight
    (after part) (witnesses part).equal

theorem equal_with_witnesses {Support : Type s} (bounded : S.HasCommonBound Support)
    {a b : S.Stage} (sortAt : Support → J.Obj) (cubeAt : Support → Nat)
    (left : ∀ part, ((C.stage a).carrier (sortAt part)).At (cubeAt part))
    (right : ∀ part, ((C.stage b).carrier (sortAt part)).At (cubeAt part))
    (witnesses : ∀ part, C.EqualityWitness (left part) (right part)) :
    ∃ common, ∃ first : S.reaches a common, ∃ second : S.reaches b common,
      ∀ part, C.move first (left part) = C.move second (right part) := by
  obtain ⟨supportStage, afterWitness⟩ := bounded (fun part => (witnesses part).stage)
  obtain ⟨both, afterLeft, afterRight⟩ := S.upper a b
  obtain ⟨common, afterSupport, afterBoth⟩ := S.upper supportStage both
  refine ⟨common, S.trans afterLeft afterBoth, S.trans afterRight afterBoth, ?_⟩
  exact C.equal_at_bound sortAt cubeAt left right witnesses _ _
    (fun part => S.trans (afterWitness part) afterSupport)

theorem equal_bounded {Support : Type s} (bounded : S.HasCommonBound Support)
    {a b : S.Stage} (sortAt : Support → J.Obj) (cubeAt : Support → Nat)
    (left : ∀ part, ((C.stage a).carrier (sortAt part)).At (cubeAt part))
    (right : ∀ part, ((C.stage b).carrier (sortAt part)).At (cubeAt part))
    (same : ∀ part, ((C.inclusion a).component (sortAt part)).apply (left part) =
      ((C.inclusion b).component (sortAt part)).apply (right part)) :
    ∃ common, ∃ first : S.reaches a common, ∃ second : S.reaches b common,
      ∀ part, C.move first (left part) = C.move second (right part) :=
  C.equal_with_witnesses bounded sortAt cubeAt left right
    (fun part => Classical.choice (C.equality_witness_exists (same part)))

end DiagramChain

/-- A chain of assigned rows with fixed, possibly infinite argument profiles.
    Its support bounds enter the theorems, not the data of a row. -/
structure SupportBoundRowChain (C : DiagramChain.{u,v,w,z} S J) where
  Operation : Type o
  Slot : Operation → Type s
  Row : S.Stage → Operation → Type r
  inputSort : (op : Operation) → Slot op → J.Obj
  inputCube : (op : Operation) → Slot op → Nat
  outputSort : Operation → J.Obj
  outputCube : Operation → Nat
  input : ∀ a {op}, Row a op → (slot : Slot op) →
    ((C.stage a).carrier (inputSort op slot)).At (inputCube op slot)
  output : ∀ a {op}, Row a op → ((C.stage a).carrier (outputSort op)).At (outputCube op)
  advance : ∀ {a b op}, S.reaches a b → Row a op → Row b op
  input_move : ∀ {a b op} (step : S.reaches a b) (row : Row a op) (slot : Slot op),
    input b (advance step row) slot = C.move step (input a row slot)
  output_move : ∀ {a b op} (step : S.reaches a b) (row : Row a op),
    output b (advance step row) = C.move step (output a row)

namespace SupportBoundRowChain

variable {C : DiagramChain.{u,v,w,z} S J} (R : SupportBoundRowChain.{u,v,w,z,o,s,r} C)

def stageRows (a : S.Stage) : ApplicationRows (C.stage a) where
  Operation := R.Operation
  Slot := R.Slot
  Row := R.Row a
  inputSort := R.inputSort
  inputCube := R.inputCube
  outputSort := R.outputSort
  outputCube := R.outputCube
  input := R.input a
  output := R.output a

def colimitRows : ApplicationRows C.colimit where
  Operation := R.Operation
  Slot := R.Slot
  Row op := (a : S.Stage) × R.Row a op
  inputSort := R.inputSort
  inputCube := R.inputCube
  outputSort := R.outputSort
  outputCube := R.outputCube
  input {op} tagged slot :=
    ((C.inclusion tagged.1).component (R.inputSort op slot)).apply (R.input tagged.1 tagged.2 slot)
  output {op} tagged :=
    ((C.inclusion tagged.1).component (R.outputSort op)).apply (R.output tagged.1 tagged.2)

def Settles : Prop :=
  ∀ a {op} (left right : R.Row a op),
    (∀ slot, R.input a left slot = R.input a right slot) →
    ∃ b, ∃ step : S.reaches a b, C.move step (R.output a left) = C.move step (R.output a right)

/-- Functional comparison with supplied equality witnesses uses no choice. -/
theorem outputs_equal_with_witnesses (settles : R.Settles) {op : R.Operation}
    (bounded : S.HasCommonBound (R.Slot op)) {a b : S.Stage}
    (left : R.Row a op) (right : R.Row b op)
    (witnesses : ∀ slot, C.EqualityWitness (R.input a left slot) (R.input b right slot)) :
    ((C.inclusion a).component (R.outputSort op)).apply (R.output a left) =
      ((C.inclusion b).component (R.outputSort op)).apply (R.output b right) := by
  obtain ⟨common, first, second, equalInputs⟩ :=
    C.equal_with_witnesses bounded (R.inputSort op) (R.inputCube op) (R.input a left) (R.input b right) witnesses
  have equalRows : ∀ slot, R.input common (R.advance first left) slot =
      R.input common (R.advance second right) slot := by
    intro slot
    rw [R.input_move, R.input_move, equalInputs slot]
  obtain ⟨later, step, equalOutputs⟩ :=
    settles common (R.advance first left) (R.advance second right) equalRows
  rw [R.output_move, R.output_move] at equalOutputs
  exact (C.include_equal_iff _ _).2 ⟨later, S.trans first step, S.trans second step,
    (C.compose first step (R.output a left)).symm.trans
      (equalOutputs.trans (C.compose second step (R.output b right)))⟩

theorem colimit_functional (bounded : ∀ op, S.HasCommonBound (R.Slot op)) (settles : R.Settles) :
    R.colimitRows.Functional (fun _ _ left right => left = right) := by
  intro op left right same
  change R.Operation at op
  change ((a : S.Stage) × R.Row a op) at left right
  exact R.outputs_equal_with_witnesses settles (bounded op) left.2 right.2
    (fun slot => Classical.choice (C.equality_witness_exists (same slot)))

theorem settles_of_generated
    (equations : ∀ a, Equations (C.stage a))
    (imposed : ∀ a, ∃ b, ∃ step : S.reaches a b,
      ∀ {i d left right}, Generated (equations a) (R.stageRows a) i d left right →
        C.move step left = C.move step right) : R.Settles := by
  intro a op left right equalInputs
  obtain ⟨b, step, respects⟩ := imposed a
  refine ⟨b, step, respects (Generated.functional (rows := R.stageRows a) left right ?_)⟩
  intro slot
  change Generated (equations a) (R.stageRows a) (R.inputSort op slot) (R.inputCube op slot)
    (R.input a left slot) (R.input a right slot)
  rw [equalInputs slot]
  exact .refl _

end SupportBoundRowChain

/-- Structural expressions in a heterogeneous table, including projections
    to dependent indices and restrictions to smaller cubes. -/
inductive TableExpr {Entry : Type s} (sortAt : Entry → J.Obj) (cubeAt : Entry → Nat) :
    J.Obj → Nat → Type (max s u v) where
  | entry (slot : Entry) : TableExpr sortAt cubeAt (sortAt slot) (cubeAt slot)
  | restrict {i d e} (sub : CubeSub d e) : TableExpr sortAt cubeAt i d → TableExpr sortAt cubeAt i e
  | project {i k d} (arrow : J.Hom i k) : TableExpr sortAt cubeAt i d → TableExpr sortAt cubeAt k d

namespace TableExpr

variable {Entry : Type s} {sortAt : Entry → J.Obj} {cubeAt : Entry → Nat}

def evaluate (X : Diagram.{u,v,w} J) (values : ∀ slot, (X.carrier (sortAt slot)).At (cubeAt slot)) :
    {i : J.Obj} → {d : Nat} → TableExpr sortAt cubeAt i d → (X.carrier i).At d
  | _, _, .entry slot => values slot
  | _, _, .restrict sub term => (X.carrier _).restrict (evaluate X values term) sub
  | _, _, .project arrow term => (X.arrow arrow).apply (evaluate X values term)

theorem evaluate_natural {X : Diagram.{u,v,w} J} {Y : Diagram.{u,v,z} J} (f : DiagramMap X Y)
    (values : ∀ slot, (X.carrier (sortAt slot)).At (cubeAt slot)) {i d}
    (term : TableExpr sortAt cubeAt i d) :
    (f.component i).apply (evaluate X values term) =
      evaluate Y (fun slot => (f.component (sortAt slot)).apply (values slot)) term := by
  induction term with
  | entry slot => rfl
  | restrict sub original ih =>
    simp only [evaluate, ← (f.component _).natural, ih]
  | project arrow original ih =>
    simp only [evaluate, ← f.commutes, ih]

end TableExpr

structure TableEquation {Entry : Type s} (sortAt : Entry → J.Obj) (cubeAt : Entry → Nat) where
  sort : J.Obj
  cube : Nat
  left : TableExpr sortAt cubeAt sort cube
  right : TableExpr sortAt cubeAt sort cube

namespace DiagramChain

variable (C : DiagramChain.{u,v,w,z} S J)

/-- A dependent table and its structural compatibility equations lift together. -/
theorem lift_structural_table {Entry : Type s} {Check : Type r}
    (entriesBound : S.HasCommonBound Entry) (checksBound : S.HasCommonBound Check)
    (sortAt : Entry → J.Obj) (cubeAt : Entry → Nat)
    (checks : Check → TableEquation sortAt cubeAt)
    (values : ∀ slot, (C.colimit.carrier (sortAt slot)).At (cubeAt slot))
    (valid : ∀ check, TableExpr.evaluate C.colimit values (checks check).left =
      TableExpr.evaluate C.colimit values (checks check).right) :
    ∃ a, ∃ originals : ∀ slot, ((C.stage a).carrier (sortAt slot)).At (cubeAt slot),
      (∀ slot, ((C.inclusion a).component (sortAt slot)).apply (originals slot) = values slot) ∧
      ∀ check, TableExpr.evaluate (C.stage a) originals (checks check).left =
        TableExpr.evaluate (C.stage a) originals (checks check).right := by
  obtain ⟨earlier, originals, represents⟩ := C.lift_bounded entriesBound sortAt cubeAt values
  have checkImages : ∀ check,
      ((C.inclusion earlier).component (checks check).sort).apply
          (TableExpr.evaluate (C.stage earlier) originals (checks check).left) =
        ((C.inclusion earlier).component (checks check).sort).apply
          (TableExpr.evaluate (C.stage earlier) originals (checks check).right) := by
    intro check
    rw [TableExpr.evaluate_natural, TableExpr.evaluate_natural, funext represents]
    exact valid check
  obtain ⟨a, advance, _, agrees⟩ := C.equal_bounded checksBound
    (fun check => (checks check).sort) (fun check => (checks check).cube)
    (fun check => TableExpr.evaluate (C.stage earlier) originals (checks check).left)
    (fun check => TableExpr.evaluate (C.stage earlier) originals (checks check).right) checkImages
  refine ⟨a, fun slot => C.move advance (originals slot), ?_, ?_⟩
  · intro slot
    exact (C.include_move advance (originals slot)).trans (represents slot)
  · intro check
    exact (TableExpr.evaluate_natural (C.advance advance) originals (checks check).left).symm.trans
      ((agrees check).trans (TableExpr.evaluate_natural (C.advance advance) originals (checks check).right))

end DiagramChain

namespace UnboundedProfile

def sorts : SortCategory where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := rfl

/-- At stage a, the input labels below a have merged into the missing label.
    The two output labels never merge. -/
def Value (a : Nat) : Type := Sum Bool (Option {n : Nat // a ≤ n})

private def constant (value : Type) : Presheaf where
  At _ := value
  restrict entry _ := entry
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def stage (a : Nat) : Diagram sorts where
  carrier _ := constant (Value a)
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private def carry (b : Nat) {a : Nat} : Value a → Value b
  | .inl flag => .inl flag
  | .inr none => .inr none
  | .inr (some token) =>
    if active : b ≤ token.val then .inr (some ⟨token.val, active⟩) else .inr none

private theorem carry_self {a : Nat} (value : Value a) : carry a value = value := by
  cases value with
  | inl flag => rfl
  | inr token =>
    cases token with
    | none => rfl
    | some token => simp [carry, token.property] <;> rfl

private theorem carry_compose {a b c : Nat} (forward : b ≤ c) (value : Value a) :
    carry c (carry b value) = carry c value := by
  cases value with
  | inl flag => rfl
  | inr token =>
    cases token with
    | none => rfl
    | some token =>
      by_cases active : c ≤ token.val
      · simp [carry, active, Nat.le_trans forward active] <;> rfl
      · by_cases earlier : b ≤ token.val <;> simp [carry, active, earlier] <;> rfl

def chain : DiagramChain DirectedStages.natural sorts where
  stage := stage
  advance {_ b} _ :=
    { component := fun _ => ⟨carry b, fun _ _ => rfl⟩
      commutes := fun _ _ => rfl }
  identity value := carry_self value
  compose _ next value := carry_compose next value

private def label (a n : Nat) : Value a :=
  if active : a ≤ n then .inr (some ⟨n, active⟩) else .inr none

private theorem label_moves {a b : Nat} (forward : a ≤ b) (n : Nat) :
    carry b (label a n) = label b n := by
  by_cases active : b ≤ n
  · simp [label, carry, active, Nat.le_trans forward active] <;> rfl
  · by_cases earlier : a ≤ n <;> simp [label, carry, active, earlier] <;> rfl

private def rowInput (a : Nat) (row : Bool) (n : Nat) : Value a :=
  if row then label a n else .inr none

def rows : SupportBoundRowChain chain where
  Operation := Unit
  Slot _ := Nat
  Row _ _ := Bool
  inputSort _ _ := ()
  inputCube _ _ := 0
  outputSort _ := ()
  outputCube _ := 0
  input a {_} row slot := rowInput a row slot
  output _ {_} row := Sum.inl row
  advance _ row := row
  input_move forward row slot := by
    cases row
    · rfl
    · exact (label_moves forward slot).symm
  output_move _ _ := rfl

theorem stage_functional (a : Nat) :
    (rows.stageRows a).Functional (fun _ _ left right => left = right) := by
  intro op left right inputs
  have compared : rowInput a left a = rowInput a right a := inputs a
  cases left <;> cases right <;> first | rfl | (simp [rowInput, label] at compared; cases compared)

theorem stage_settles : rows.Settles := by
  intro a op left right same
  have outputs := stage_functional a (op := op) left right same
  exact ⟨a, DirectedStages.natural.refl a, congrArg (chain.move (DirectedStages.natural.refl a)) outputs⟩

private def firstStage : DirectedStages.natural.Stage := (0 : Nat)

theorem colimit_inputs_equal (slot : Nat) :
    rows.colimitRows.input (op := ()) (⟨firstStage, false⟩ : rows.colimitRows.Row ()) slot =
      rows.colimitRows.input (op := ()) ⟨firstStage, true⟩ slot := by
  apply (chain.include_equal_iff _ _).mpr
  change ∃ later, ∃ left : 0 ≤ later, ∃ right : 0 ≤ later,
    carry later (rowInput 0 false slot) = carry later (rowInput 0 true slot)
  refine ⟨slot + 1, Nat.zero_le _, Nat.zero_le _, ?_⟩
  rw [show rowInput 0 true slot = label 0 slot from rfl, label_moves (Nat.zero_le _)]
  simp [rowInput, carry, label, Nat.not_succ_le_self] <;> rfl

theorem colimit_outputs_unequal :
    rows.colimitRows.output (op := ()) (⟨firstStage, false⟩ : rows.colimitRows.Row ()) ≠
      rows.colimitRows.output (op := ()) ⟨firstStage, true⟩ := by
  intro same
  obtain ⟨later, _, _, eq⟩ := (chain.include_equal_iff _ _).mp same
  change (Sum.inl false : Value later) = .inl true at eq
  cases eq

/-- Pairwise directedness alone does not make countably supported rows functional. -/
theorem colimit_not_functional : ¬ rows.colimitRows.Functional (fun _ _ left right => left = right) := by
  intro functional
  exact colimit_outputs_unequal (functional (op := ()) ⟨firstStage, false⟩ ⟨firstStage, true⟩ colimit_inputs_equal)

end UnboundedProfile
end NatCubical.Glue.Sections.PrincipalMatching
