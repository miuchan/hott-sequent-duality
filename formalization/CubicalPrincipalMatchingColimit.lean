import CubicalPrincipalMatchingCongruence

namespace NatCubical.Glue.Sections.PrincipalMatching

open BoundSides (CubeSub)

universe u v w x z o s r

/-- A nonempty preordered stage set in which each pair of stages has a common upper stage. -/
structure DirectedStages where
  Stage : Type z
  reaches : Stage → Stage → Prop
  start : Stage
  refl : ∀ a, reaches a a
  trans : ∀ {a b c}, reaches a b → reaches b c → reaches a c
  upper : ∀ a b, ∃ c, reaches a c ∧ reaches b c

def DirectedStages.natural : DirectedStages where
  Stage := Nat
  reaches := Nat.le
  start := 0
  refl := Nat.le_refl
  trans := Nat.le_trans
  upper left right := ⟨max left right, Nat.le_max_left _ _, Nat.le_max_right _ _⟩

variable {S : DirectedStages.{z}} {J : SortCategory.{u,v}}

structure DiagramChain (S : DirectedStages.{z}) (J : SortCategory.{u,v}) where
  stage : S.Stage → Diagram.{u,v,w} J
  advance : ∀ {a b}, S.reaches a b → DiagramMap (stage a) (stage b)
  identity : ∀ {a i d} (value : ((stage a).carrier i).At d),
    ((advance (S.refl a)).component i).apply value = value
  compose : ∀ {a b c i d} (first : S.reaches a b) (next : S.reaches b c)
    (value : ((stage a).carrier i).At d),
    ((advance next).component i).apply (((advance first).component i).apply value) =
      ((advance (S.trans first next)).component i).apply value

namespace DiagramChain

variable (C : DiagramChain.{u,v,w,z} S J)

/-- A stage value with its stage retained until the common-stage relation is imposed. -/
def Tagged (i : J.Obj) (d : Nat) : Type (max z w) :=
  (a : S.Stage) × ((C.stage a).carrier i).At d

def move {a b : S.Stage} {i d} (step : S.reaches a b) (value : ((C.stage a).carrier i).At d) :
    ((C.stage b).carrier i).At d :=
  ((C.advance step).component i).apply value

def Eventual {i d} (left right : C.Tagged i d) : Prop :=
  ∃ later, ∃ first : S.reaches left.1 later, ∃ second : S.reaches right.1 later,
    C.move first left.2 = C.move second right.2

theorem equality_moves {a b c e : S.Stage} {i d}
    (first : S.reaches a c) (second : S.reaches b c) (next : S.reaches c e)
    {left : ((C.stage a).carrier i).At d} {right : ((C.stage b).carrier i).At d}
    (equal : C.move first left = C.move second right) :
    C.move (S.trans first next) left = C.move (S.trans second next) right := by
  exact (C.compose first next left).symm.trans
    ((congrArg (C.move next) equal).trans (C.compose second next right))

theorem eventual_refl {i d} (value : C.Tagged i d) : C.Eventual value value :=
  ⟨value.1, S.refl _, S.refl _, rfl⟩

theorem eventual_symm {i d} {left right : C.Tagged i d}
    (equal : C.Eventual left right) : C.Eventual right left := by
  obtain ⟨later, first, second, eq⟩ := equal
  exact ⟨later, second, first, eq.symm⟩

theorem eventual_trans {i d} {left middle right : C.Tagged i d}
    (firstEq : C.Eventual left middle) (nextEq : C.Eventual middle right) :
    C.Eventual left right := by
  obtain ⟨firstStage, first, middleFirst, eqFirst⟩ := firstEq
  obtain ⟨secondStage, middleSecond, second, eqSecond⟩ := nextEq
  obtain ⟨common, fromFirst, fromSecond⟩ := S.upper firstStage secondStage
  exact ⟨common, S.trans first fromFirst, S.trans second fromSecond,
    (C.equality_moves first middleFirst fromFirst eqFirst).trans
      (C.equality_moves middleSecond second fromSecond eqSecond)⟩

def eventualSetoid (i : J.Obj) (d : Nat) : Setoid (C.Tagged i d) :=
  ⟨C.Eventual, ⟨C.eventual_refl, C.eventual_symm, C.eventual_trans⟩⟩

def restrictTagged {i d e} (value : C.Tagged i d) (sub : CubeSub d e) : C.Tagged i e :=
  ⟨value.1, ((C.stage value.1).carrier i).restrict value.2 sub⟩

theorem restrict_eventual {i d e} (sub : CubeSub d e) {left right : C.Tagged i d}
    (equal : C.Eventual left right) :
    C.Eventual (C.restrictTagged left sub) (C.restrictTagged right sub) := by
  obtain ⟨later, first, second, eq⟩ := equal
  refine ⟨later, first, second, ?_⟩
  change C.move first (((C.stage left.1).carrier i).restrict left.2 sub) =
    C.move second (((C.stage right.1).carrier i).restrict right.2 sub)
  exact (((C.advance first).component i).natural left.2 sub).symm.trans
    ((congrArg (fun v => ((C.stage later).carrier i).restrict v sub) eq).trans
      (((C.advance second).component i).natural right.2 sub))

def projectTagged {i j d} (f : J.Hom i j) (value : C.Tagged i d) : C.Tagged j d :=
  ⟨value.1, ((C.stage value.1).arrow f).apply value.2⟩

theorem project_eventual {i j d} (f : J.Hom i j) {left right : C.Tagged i d}
    (equal : C.Eventual left right) :
    C.Eventual (C.projectTagged f left) (C.projectTagged f right) := by
  obtain ⟨later, first, second, eq⟩ := equal
  exact ⟨later, first, second,
    ((C.advance first).commutes f left.2).symm.trans
      ((congrArg ((C.stage later).arrow f).apply eq).trans ((C.advance second).commutes f right.2))⟩

def colimitCarrier (i : J.Obj) : Presheaf.{max z w} where
  At d := Quotient (C.eventualSetoid i d)
  restrict {d e} value sub :=
    Quotient.lift (fun tag => Quotient.mk (C.eventualSetoid i e) (C.restrictTagged tag sub))
      (fun _ _ same => Quotient.sound (C.restrict_eventual sub same)) value
  identity value := Quotient.inductionOn value fun tag =>
    congrArg (Quotient.mk _) (Sigma.ext rfl (heq_of_eq (((C.stage tag.1).carrier i).identity tag.2)))
  compose value first next := Quotient.inductionOn value fun tag =>
    congrArg (Quotient.mk _) (Sigma.ext rfl (heq_of_eq (((C.stage tag.1).carrier i).compose tag.2 first next)))
  congruent := by
    intro d e value first next same
    exact Quotient.inductionOn value fun tag =>
      congrArg (Quotient.mk _) (Sigma.ext rfl (heq_of_eq (((C.stage tag.1).carrier i).congruent tag.2 same)))

def colimitArrow {i j} (f : J.Hom i j) : Map (C.colimitCarrier i) (C.colimitCarrier j) where
  apply {d} value :=
    Quotient.lift (fun tag => Quotient.mk (C.eventualSetoid j d) (C.projectTagged f tag))
      (fun _ _ same => Quotient.sound (C.project_eventual f same)) value
  natural value sub := Quotient.inductionOn value fun tag =>
    congrArg (Quotient.mk _) (Sigma.ext rfl (heq_of_eq (((C.stage tag.1).arrow f).natural tag.2 sub)))

/-- Pointwise filtered colimit with natural cube restriction and structural projections. -/
def colimit : Diagram.{u,v,max z w} J where
  carrier := C.colimitCarrier
  arrow := C.colimitArrow
  identity value := Quotient.inductionOn value fun tag =>
    congrArg (Quotient.mk _) (Sigma.ext rfl (heq_of_eq ((C.stage tag.1).identity tag.2)))
  compose first next value := Quotient.inductionOn value fun tag =>
    congrArg (Quotient.mk _) (Sigma.ext rfl (heq_of_eq ((C.stage tag.1).compose first next tag.2)))

def inclusion (a : S.Stage) : DiagramMap (C.stage a) C.colimit where
  component i := ⟨fun {d} value => Quotient.mk (C.eventualSetoid i d) ⟨a, value⟩, fun _ _ => rfl⟩
  commutes _ _ := rfl

theorem include_equal_iff {a b i d} (left : ((C.stage a).carrier i).At d)
    (right : ((C.stage b).carrier i).At d) :
    ((C.inclusion a).component i).apply left = ((C.inclusion b).component i).apply right ↔
      C.Eventual ⟨a, left⟩ ⟨b, right⟩ :=
  ⟨Quotient.exact, fun same => Quotient.sound (s := C.eventualSetoid i d) same⟩

theorem include_move {a b i d} (step : S.reaches a b) (value : ((C.stage a).carrier i).At d) :
    ((C.inclusion b).component i).apply (C.move step value) = ((C.inclusion a).component i).apply value :=
  (C.include_equal_iff _ _).2 ⟨b, S.refl _, step, C.identity _⟩

theorem represented {i d} (value : (C.colimit.carrier i).At d) :
    ∃ a, ∃ original : ((C.stage a).carrier i).At d, ((C.inclusion a).component i).apply original = value :=
  Quotient.inductionOn value fun tag => ⟨tag.1, tag.2, rfl⟩

structure Cocone (Y : Diagram.{u,v,x} J) where
  maps : ∀ a, DiagramMap (C.stage a) Y
  compatible : ∀ {a b i d} (step : S.reaches a b) (value : ((C.stage a).carrier i).At d),
    ((maps b).component i).apply (C.move step value) = ((maps a).component i).apply value

namespace Cocone

variable {C} {Y : Diagram.{u,v,x} J} (cone : C.Cocone Y)

def valueAt {i d} (value : (C.colimit.carrier i).At d) : (Y.carrier i).At d :=
  Quotient.lift (fun tag => ((cone.maps tag.1).component i).apply tag.2)
    (by
      intro left right same
      obtain ⟨later, first, second, equal⟩ := same
      exact (cone.compatible first left.2).symm.trans
        ((congrArg ((cone.maps later).component i).apply equal).trans
          (cone.compatible second right.2))) value

def factor : DiagramMap C.colimit Y where
  component i :=
    ⟨cone.valueAt, fun value sub => Quotient.inductionOn value fun tag =>
      ((cone.maps tag.1).component i).natural tag.2 sub⟩
  commutes f value := Quotient.inductionOn value fun tag => (cone.maps tag.1).commutes f tag.2

theorem factor_include {a i d} (value : ((C.stage a).carrier i).At d) :
    (cone.factor.component i).apply (((C.inclusion a).component i).apply value) =
      ((cone.maps a).component i).apply value := rfl

theorem factor_unique (f : DiagramMap C.colimit Y)
    (commutes : ∀ a i d (value : ((C.stage a).carrier i).At d),
      (f.component i).apply (((C.inclusion a).component i).apply value) =
        ((cone.maps a).component i).apply value) :
    f = cone.factor := by
  apply DiagramMap.ext_components
  intro i d value
  exact Quotient.inductionOn value fun tag => commutes tag.1 i d tag.2

end Cocone

theorem lift_supported {Index : Type x} (sortAt : Index → J.Obj) (cubeAt : Index → Nat)
    (values : ∀ part, (C.colimit.carrier (sortAt part)).At (cubeAt part))
    (stages : Index → S.Stage)
    (original : ∀ part, ((C.stage (stages part)).carrier (sortAt part)).At (cubeAt part))
    (represents : ∀ part, ((C.inclusion (stages part)).component (sortAt part)).apply (original part) = values part)
    {common : S.Stage} (bounded : ∀ part, S.reaches (stages part) common) :
    ∃ originals : ∀ part, ((C.stage common).carrier (sortAt part)).At (cubeAt part),
      ∀ part, ((C.inclusion common).component (sortAt part)).apply (originals part) = values part :=
  ⟨fun part => C.move (bounded part) (original part),
    fun part => (C.include_move (bounded part) (original part)).trans (represents part)⟩

/-- A finite heterogeneous table of colimit cells has an actual representative
    table at a common stage. -/
theorem lift_finite {n : Nat} (sortAt : Fin n → J.Obj) (cubeAt : Fin n → Nat)
    (values : ∀ part, (C.colimit.carrier (sortAt part)).At (cubeAt part)) :
    ∃ common, ∃ originals : ∀ part, ((C.stage common).carrier (sortAt part)).At (cubeAt part),
      ∀ part, ((C.inclusion common).component (sortAt part)).apply (originals part) = values part := by
  induction n with
  | zero =>
    exact ⟨S.start, fun part => Fin.elim0 part, fun part => Fin.elim0 part⟩
  | succ n ih =>
    obtain ⟨firstStage, firstValue, firstEq⟩ := C.represented (values 0)
    obtain ⟨tailStage, tail, tailEq⟩ := ih (fun part => sortAt part.succ) (fun part => cubeAt part.succ)
      (fun part => values part.succ)
    obtain ⟨common, firstMove, tailMove⟩ := S.upper firstStage tailStage
    refine ⟨common, fun part => Fin.cases (C.move firstMove firstValue)
      (fun tailPart => C.move tailMove (tail tailPart)) part, ?_⟩
    intro part
    refine Fin.cases ?_ (fun tailPart => ?_) part
    · simpa only [Fin.cases_zero] using (C.include_move firstMove firstValue).trans firstEq
    · simpa only [Fin.cases_succ] using (C.include_move tailMove (tail tailPart)).trans (tailEq tailPart)

/-- A finite heterogeneous table of equalities between two given stage tables
    has witnesses at a common later stage. -/
theorem equal_finite {a b : S.Stage} {n : Nat} (sortAt : Fin n → J.Obj) (cubeAt : Fin n → Nat)
    (left : ∀ part, ((C.stage a).carrier (sortAt part)).At (cubeAt part))
    (right : ∀ part, ((C.stage b).carrier (sortAt part)).At (cubeAt part))
    (same : ∀ part, ((C.inclusion a).component (sortAt part)).apply (left part) =
      ((C.inclusion b).component (sortAt part)).apply (right part)) :
    ∃ common, ∃ first : S.reaches a common, ∃ second : S.reaches b common,
      ∀ part, C.move first (left part) = C.move second (right part) := by
  induction n with
  | zero =>
    obtain ⟨common, first, second⟩ := S.upper a b
    exact ⟨common, first, second, fun part => Fin.elim0 part⟩
  | succ n ih =>
    obtain ⟨firstStage, firstLeft, firstRight, firstEq⟩ := (C.include_equal_iff _ _).1 (same 0)
    obtain ⟨tailStage, tailLeft, tailRight, tailEq⟩ :=
      ih (fun part => sortAt part.succ) (fun part => cubeAt part.succ)
        (fun part => left part.succ) (fun part => right part.succ) (fun part => same part.succ)
    obtain ⟨common, firstMove, tailMove⟩ := S.upper firstStage tailStage
    refine ⟨common, S.trans firstLeft firstMove, S.trans firstRight firstMove, fun part => Fin.cases ?_ (fun p => ?_) part⟩
    · exact C.equality_moves firstLeft firstRight firstMove firstEq
    · exact C.equality_moves tailLeft tailRight tailMove (tailEq p)

end DiagramChain

/-- Transported application rows retain their external profile throughout the chain. -/
structure FiniteRowChain (C : DiagramChain.{u,v,w,z} S J) where
  Operation : Type o
  arity : Operation → Nat
  Row : S.Stage → Operation → Type r
  inputSort : (op : Operation) → Fin (arity op) → J.Obj
  inputCube : (op : Operation) → Fin (arity op) → Nat
  outputSort : Operation → J.Obj
  outputCube : Operation → Nat
  input : ∀ a {op}, Row a op → (slot : Fin (arity op)) →
    ((C.stage a).carrier (inputSort op slot)).At (inputCube op slot)
  output : ∀ a {op}, Row a op → ((C.stage a).carrier (outputSort op)).At (outputCube op)
  advance : ∀ {a b op}, S.reaches a b → Row a op → Row b op
  input_move : ∀ {a b op} (step : S.reaches a b) (row : Row a op) (slot : Fin (arity op)),
    input b (advance step row) slot = C.move step (input a row slot)
  output_move : ∀ {a b op} (step : S.reaches a b) (row : Row a op),
    output b (advance step row) = C.move step (output a row)

namespace FiniteRowChain

variable {C : DiagramChain.{u,v,w,z} S J} (R : FiniteRowChain.{u,v,w,z,o,r} C)

def stageRows (a : S.Stage) : ApplicationRows (C.stage a) where
  Operation := R.Operation
  Slot op := Fin (R.arity op)
  Row := R.Row a
  inputSort := R.inputSort
  inputCube := R.inputCube
  outputSort := R.outputSort
  outputCube := R.outputCube
  input := R.input a
  output := R.output a

def colimitRows : ApplicationRows C.colimit where
  Operation := R.Operation
  Slot op := Fin (R.arity op)
  Row op := (a : S.Stage) × R.Row a op
  inputSort := R.inputSort
  inputCube := R.inputCube
  outputSort := R.outputSort
  outputCube := R.outputCube
  input {op} tagged slot :=
    ((C.inclusion tagged.1).component (R.inputSort op slot)).apply (R.input tagged.1 tagged.2 slot)
  output {op} tagged :=
    ((C.inclusion tagged.1).component (R.outputSort op)).apply (R.output tagged.1 tagged.2)

/-- Intermediate rows may have conflicting outputs. Equal inputs must have
    their outputs identified by some later stage. -/
def Settles : Prop :=
  ∀ a {op} (left right : R.Row a op),
    (∀ slot, R.input a left slot = R.input a right slot) →
    ∃ b, ∃ step : S.reaches a b, C.move step (R.output a left) = C.move step (R.output a right)

theorem colimit_functional (settles : R.Settles) :
    R.colimitRows.Functional (fun _ _ left right => left = right) := by
  intro op left right same
  change R.Operation at op
  change ((a : S.Stage) × R.Row a op) at left right
  change ∀ slot : Fin (R.arity op),
    ((C.inclusion left.1).component (R.inputSort op slot)).apply (R.input left.1 left.2 slot) =
      ((C.inclusion right.1).component (R.inputSort op slot)).apply (R.input right.1 right.2 slot) at same
  change ((C.inclusion left.1).component (R.outputSort op)).apply (R.output left.1 left.2) =
    ((C.inclusion right.1).component (R.outputSort op)).apply (R.output right.1 right.2)
  obtain ⟨common, first, second, equalInputs⟩ :=
    C.equal_finite (R.inputSort op) (R.inputCube op) (R.input left.1 left.2)
      (R.input right.1 right.2) same
  have equalRows : ∀ slot, R.input common (R.advance first left.2) slot =
      R.input common (R.advance second right.2) slot := by
    intro slot
    rw [R.input_move, R.input_move, equalInputs slot]
  obtain ⟨later, step, equalOutputs⟩ :=
    settles common (R.advance first left.2) (R.advance second right.2) equalRows
  rw [R.output_move, R.output_move] at equalOutputs
  exact (C.include_equal_iff _ _).2 ⟨later, S.trans first step, S.trans second step,
    (C.compose first step (R.output left.1 left.2)).symm.trans
      (equalOutputs.trans (C.compose second step (R.output right.1 right.2)))⟩

/-- The actual Generated quotient at a later stage supplies the needed row
    settlement rule. The transition may impose more equations as well. -/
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

end FiniteRowChain

namespace DiagramChain

variable (C : DiagramChain.{u,v,w,z} S J)

/-- If a transition factors through the generated congruence at a stage, its
    equations hold in the colimit with that transition as an equality witness. -/
theorem generated_eventual {a b : S.Stage} (step : S.reaches a b)
    (equations : Equations (C.stage a)) (rows : ApplicationRows (C.stage a))
    (descended : DiagramMap (Generated.congruence equations rows).quotient (C.stage b))
    (factors : ∀ i d (value : ((C.stage a).carrier i).At d),
      (descended.component i).apply (((Generated.congruence equations rows).project.component i).apply value) =
        C.move step value)
    {i d left right} (derived : Generated equations rows i d left right) :
    C.Eventual ⟨a, left⟩ ⟨a, right⟩ := by
  exact ⟨b, step, step, (factors i d left).symm.trans
    ((congrArg (descended.component i).apply (Generated.quotient_equal_iff.mpr derived)).trans
      (factors i d right))⟩

end DiagramChain

/-- Consecutive maps suffice to specify a natural-number chain. -/
structure SuccessorSequence (J : SortCategory.{u,v}) where
  stage : Nat → Diagram.{u,v,w} J
  next : ∀ a, DiagramMap (stage a) (stage (a + 1))

namespace SuccessorSequence

variable (Q : SuccessorSequence.{u,v,w} J)

private def identityMap (X : Diagram.{u,v,w} J) : DiagramMap X X where
  component i := Map.identityMap (X.carrier i)
  commutes _ _ := rfl

private def thenMap {X Y Z : Diagram.{u,v,w} J}
    (first : DiagramMap X Y) (next : DiagramMap Y Z) : DiagramMap X Z where
  component i := (first.component i).thenMap (next.component i)
  commutes arrow value := (next.commutes arrow ((first.component _).apply value)).trans
    (congrArg (next.component _).apply (first.commutes arrow value))

def advance (a : Nat) : (b : Nat) → a ≤ b → DiagramMap (Q.stage a) (Q.stage b)
  | 0, below => by
    have same : a = 0 := Nat.eq_zero_of_le_zero below
    subst a
    exact identityMap _
  | b + 1, below =>
    if same : a = b + 1 then by
      subst a
      exact identityMap _
    else thenMap (advance a b (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne below same))) (Q.next b)

theorem advance_refl {a i d} (value : ((Q.stage a).carrier i).At d) :
    ((Q.advance a a (Nat.le_refl a)).component i).apply value = value := by
  cases a <;> simp [advance, identityMap, Map.identityMap]

theorem advance_step {a b i d} (below : a ≤ b) (value : ((Q.stage a).carrier i).At d) :
    ((Q.advance a (b + 1) (Nat.le_succ_of_le below)).component i).apply value =
      ((Q.next b).component i).apply (((Q.advance a b below).component i).apply value) := by
  have notSame : a ≠ b + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le below)
  simp [advance, notSame, thenMap, Map.thenMap]

theorem advance_compose {a b c i d} (first : a ≤ b) (next : b ≤ c)
    (value : ((Q.stage a).carrier i).At d) :
    ((Q.advance b c next).component i).apply (((Q.advance a b first).component i).apply value) =
      ((Q.advance a c (Nat.le_trans first next)).component i).apply value := by
  induction c with
  | zero =>
    have bZero : b = 0 := Nat.eq_zero_of_le_zero next
    subst b
    have aZero : a = 0 := Nat.eq_zero_of_le_zero first
    subst a
    rw [Q.advance_refl]
  | succ c ih =>
    by_cases same : b = c + 1
    · subst b
      rw [Q.advance_refl]
    · have short : b ≤ c := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne next same)
      have firstShort : a ≤ c := Nat.le_trans first short
      calc
        _ = ((Q.next c).component i).apply
              (((Q.advance b c short).component i).apply (((Q.advance a b first).component i).apply value)) :=
          Q.advance_step short _
        _ = ((Q.next c).component i).apply (((Q.advance a c firstShort).component i).apply value) :=
          congrArg ((Q.next c).component i).apply (ih short)
        _ = _ := (Q.advance_step firstShort value).symm

def chain : DiagramChain DirectedStages.natural J where
  stage := Q.stage
  advance {a b} below := Q.advance a b below
  identity value := Q.advance_refl value
  compose first next value := Q.advance_compose first next value

variable (initial : Diagram.{u,v,w} J)
variable (equations : ∀ X : Diagram.{u,v,w} J, Equations X)
variable (rows : ∀ X : Diagram.{u,v,w} J, ApplicationRows.{u,v,w,o,s,r} X)

def quotientStage : Nat → Diagram.{u,v,w} J
  | 0 => initial
  | a + 1 =>
    let atStage := quotientStage a
    (Generated.congruence (equations atStage) (rows atStage)).quotient

/-- An actual chain whose successor maps take the generated quotient. -/
def generated : SuccessorSequence.{u,v,w} J where
  stage := quotientStage initial equations rows
  next a :=
    let atStage := quotientStage initial equations rows a
    (Generated.congruence (equations atStage) (rows atStage)).project

theorem generated_equality_at_successor {a i d}
    {left right : (((generated initial equations rows).stage a).carrier i).At d}
    (derived : Generated (equations ((generated initial equations rows).stage a))
      (rows ((generated initial equations rows).stage a)) i d left right) :
    (((generated initial equations rows).next a).component i).apply left =
      (((generated initial equations rows).next a).component i).apply right :=
  Generated.quotient_equal_iff.mpr derived

theorem generated_equality_in_colimit {a i d}
    {left right : (((generated initial equations rows).stage a).carrier i).At d}
    (derived : Generated (equations ((generated initial equations rows).stage a))
      (rows ((generated initial equations rows).stage a)) i d left right) :
    ((((generated initial equations rows).chain.inclusion a).component i).apply left) =
      ((((generated initial equations rows).chain.inclusion a).component i).apply right) := by
  let sequence := generated initial equations rows
  apply (sequence.chain.include_equal_iff left right).2
  change ∃ b, ∃ first : a ≤ b, ∃ second : a ≤ b,
    ((sequence.advance a b first).component i).apply left =
      ((sequence.advance a b second).component i).apply right
  refine ⟨a + 1, Nat.le_succ a, Nat.le_succ a, ?_⟩
  rw [sequence.advance_step (Nat.le_refl a), sequence.advance_step (Nat.le_refl a),
    sequence.advance_refl, sequence.advance_refl]
  exact generated_equality_at_successor initial equations rows derived

end SuccessorSequence
end NatCubical.Glue.Sections.PrincipalMatching
