import CubicalPrincipalMatchingTheoryInterpretation

namespace NatCubical.Glue.Sections.PrincipalMatching

open LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {X Y Z : Diagram.{m,m,m} J}

namespace DiagramPullback

variable (f : DiagramMap X Z) (g : DiagramMap Y Z)

/-- Cubical restriction in the diagram pullback is the presheaf pullback at
    each sort. Structural projections act on both components. -/
def presheaf (i : J.Obj) : Presheaf.{m} :=
  (g.component i).pullback (f.component i)

def diagram : Diagram.{m,m,m} J where
  carrier := presheaf f g
  arrow arrow := {
    apply p := ⟨((X.arrow arrow).apply p.val.1, (Y.arrow arrow).apply p.val.2),
      (g.commutes arrow p.val.2).symm.trans (
        (congrArg (Z.arrow arrow).apply p.property).trans (f.commutes arrow p.val.1))⟩
    natural p sub := Subtype.ext (Prod.ext ((X.arrow arrow).natural p.val.1 sub)
      ((Y.arrow arrow).natural p.val.2 sub)) }
  identity p := Subtype.ext (Prod.ext (X.identity p.val.1) (Y.identity p.val.2))
  compose first next p := Subtype.ext (Prod.ext
    (X.compose first next p.val.1) (Y.compose first next p.val.2))

def left : DiagramMap (diagram f g) X where
  component _ := ⟨fun p => p.val.1, fun _ _ => rfl⟩
  commutes _ _ := rfl

def right : DiagramMap (diagram f g) Y where
  component _ := ⟨fun p => p.val.2, fun _ _ => rfl⟩
  commutes _ _ := rfl

theorem commutes : composeMap (left f g) f = composeMap (right f g) g :=
  DiagramMap.ext_components fun _ _ p => p.property.symm

variable {W : Diagram.{m,m,m} J}

def lift (leftMap : DiagramMap W X) (rightMap : DiagramMap W Y)
    (square : composeMap leftMap f = composeMap rightMap g) :
    DiagramMap W (diagram f g) where
  component i := {
    apply p := ⟨((leftMap.component i).apply p, (rightMap.component i).apply p),
      (congrArg (fun map : DiagramMap W Z => (map.component i).apply p) square).symm⟩
    natural p sub := Subtype.ext (Prod.ext
      ((leftMap.component i).natural p sub) ((rightMap.component i).natural p sub)) }
  commutes arrow p := Subtype.ext (Prod.ext
    (leftMap.commutes arrow p) (rightMap.commutes arrow p))

theorem lift_unique {leftMap : DiagramMap W X} {rightMap : DiagramMap W Y}
    {square : composeMap leftMap f = composeMap rightMap g} (other : DiagramMap W (diagram f g))
    (toLeft : composeMap other (left f g) = leftMap) (toRight : composeMap other (right f g) = rightMap) :
    other = lift f g leftMap rightMap square :=
  DiagramMap.ext_components fun i _ p => Subtype.ext (Prod.ext
    (congrArg (fun map : DiagramMap W X => (map.component i).apply p) toLeft)
    (congrArg (fun map : DiagramMap W Y => (map.component i).apply p) toRight))

end DiagramPullback

namespace DemandInterpretation.Pullback

variable {f : DiagramMap X Z} {g : DiagramMap Y Z}
  {x : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X}
  {y : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  {z : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Z}
  (fx : DemandInterpretation.Map x z f) (gy : DemandInterpretation.Map y z g)
  (functional : TargetEvaluation.Functional z)

/-- Compatibility concerns actual arguments, without any equality between
    the two maps' choices of row witnesses in the common model. -/
structure Row (op : R.Operation) where
  left : x.Row op
  right : y.Row op
  agrees : ∀ slot, (f.component (R.inputSort op slot)).apply (x.input left slot) =
    (g.component (R.inputSort op slot)).apply (y.input right slot)

include fx gy functional in
theorem output_agrees {op} (row : Row (f := f) (g := g) (x := x) (y := y) op) :
    (f.component (R.outputSort op)).apply (x.output row.left) =
      (g.component (R.outputSort op)).apply (y.output row.right) :=
  (fx.output row.left).symm.trans ((functional (fx.row row.left) (gy.row row.right)
    (fun slot => (fx.input row.left slot).trans ((row.agrees slot).trans (gy.input row.right slot).symm))).trans
    (gy.output row.right))

def records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R (DiagramPullback.diagram f g) where
  Row := Row
  input row slot := ⟨(x.input row.left slot, y.input row.right slot), (row.agrees slot).symm⟩
  output row := ⟨(x.output row.left, y.output row.right), (output_agrees fx gy functional row).symm⟩

def leftRows : DemandInterpretation.Map (records fx gy functional) x (DiagramPullback.left f g) where
  row row := row.left
  input _ _ := rfl
  output _ := rfl

def rightRows : DemandInterpretation.Map (records fx gy functional) y (DiagramPullback.right f g) where
  row row := row.right
  input _ _ := rfl
  output _ := rfl

variable {W : Diagram.{m,m,m} J}
  {w : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R W}
  {leftMap : DiagramMap W X} {rightMap : DiagramMap W Y}

def liftRows (leftRows : DemandInterpretation.Map w x leftMap)
    (rightRows : DemandInterpretation.Map w y rightMap)
    (square : composeMap leftMap f = composeMap rightMap g) :
    DemandInterpretation.Map w (records fx gy functional) (DiagramPullback.lift f g leftMap rightMap square) where
  row row := ⟨leftRows.row row, rightRows.row row, fun slot => by
    rw [leftRows.input row slot, rightRows.input row slot]
    exact congrArg (fun map : DiagramMap W Z => (map.component _).apply (w.input row slot)) square⟩
  input row slot := Subtype.ext (Prod.ext (leftRows.input row slot) (rightRows.input row slot))
  output row := Subtype.ext (Prod.ext (leftRows.output row) (rightRows.output row))

variable {scope : DemandScope.{m,m,m} J} {env : scope.Env (DiagramPullback.diagram f g)}

/-- A well-founded typed expression can be evaluated in the pullback
    exactly when it evaluates in both coordinates. -/
theorem combine_evaluation {i d} (term : DemandTerm R scope i d)
    {a : (X.carrier i).At d} {b : (Y.carrier i).At d}
    (evalA : DemandTerm.Eval x (env.map (DiagramPullback.left f g)) term a)
    (evalB : DemandTerm.Eval y (env.map (DiagramPullback.right f g)) term b) :
    ∃ compatible : (g.component i).apply b = (f.component i).apply a,
      DemandTerm.Eval (records fx gy functional) env term ⟨(a, b), compatible⟩ := by
  induction term with
  | var name =>
    have leftValue := TargetEvaluation.inspect x _ evalA
    have rightValue := TargetEvaluation.inspect y _ evalB
    subst a
    subst b
    exact ⟨(env name).property, .var name⟩
  | restrict sub _ ih =>
    obtain ⟨_, childA, rfl⟩ := TargetEvaluation.inspect x _ evalA
    obtain ⟨_, childB, rfl⟩ := TargetEvaluation.inspect y _ evalB
    obtain ⟨_, found⟩ := ih childA childB
    exact ⟨_, .restrict sub found⟩
  | project arrow _ ih =>
    obtain ⟨_, childA, rfl⟩ := TargetEvaluation.inspect x _ evalA
    obtain ⟨_, childB, rfl⟩ := TargetEvaluation.inspect y _ evalB
    obtain ⟨_, found⟩ := ih childA childB
    exact ⟨_, .project arrow found⟩
  | call op arguments ih =>
    obtain ⟨first, evalFirst, rfl⟩ := TargetEvaluation.inspect x _ evalA
    obtain ⟨second, evalSecond, rfl⟩ := TargetEvaluation.inspect y _ evalB
    have each := fun slot => ih slot (evalFirst slot) (evalSecond slot)
    let row : Row (f := f) (g := g) (x := x) (y := y) op :=
      ⟨first, second, fun slot => (each slot).elim (fun agrees _ => agrees.symm)⟩
    exact ⟨(output_agrees fx gy functional row).symm, DemandTerm.Eval.call (records := records fx gy functional) (env := env) arguments row
      (fun slot => (each slot).elim (fun _ found => found))⟩

theorem eval_iff {i d} (term : DemandTerm R scope i d)
    (result : ((DiagramPullback.diagram f g).carrier i).At d) :
    DemandTerm.Eval (records fx gy functional) env term result ↔
      DemandTerm.Eval x (env.map (DiagramPullback.left f g)) term result.val.1 ∧
        DemandTerm.Eval y (env.map (DiagramPullback.right f g)) term result.val.2 := by
  constructor
  · intro eval
    exact ⟨eval.map (leftRows fx gy functional), eval.map (rightRows fx gy functional)⟩
  · rintro ⟨first, second⟩
    exact (combine_evaluation fx gy functional term first second).elim fun _ result => result

theorem holds_iff (test : DemandTest R scope) :
    test.Holds (records fx gy functional) env ↔
      test.Holds x (env.map (DiagramPullback.left f g)) ∧
        test.Holds y (env.map (DiagramPullback.right f g)) := by
  constructor
  · intro holds
    exact ⟨DemandTest.holds_map (leftRows fx gy functional) holds,
      DemandTest.holds_map (rightRows fx gy functional) holds⟩
  · rintro ⟨holdsA, holdsB⟩
    cases test with
    | defined term =>
      obtain ⟨_, first⟩ := holdsA
      obtain ⟨_, second⟩ := holdsB
      obtain ⟨_, eval⟩ := combine_evaluation fx gy functional term first second
      exact ⟨_, eval⟩
    | equal first second =>
      obtain ⟨_, leftFirst, leftSecond⟩ := holdsA
      obtain ⟨_, rightFirst, rightSecond⟩ := holdsB
      obtain ⟨_, evaluates⟩ := combine_evaluation fx gy functional first leftFirst rightFirst
      exact ⟨_, evaluates, (eval_iff fx gy functional second _).mpr ⟨leftSecond, rightSecond⟩⟩

theorem full {templates} (first : FullTarget x templates) (second : FullTarget y templates) :
    FullTarget (records fx gy functional) templates where
  functional row next same := Subtype.ext (Prod.ext
    (first.functional row.left next.left (fun slot => congrArg (fun p => p.val.1) (same slot)))
    (second.functional row.right next.right (fun slot => congrArg (fun p => p.val.2) (same slot))))
  eligible {op} env guards := by
    have parts := fun guard => (holds_iff fx gy functional _).mp (guards guard)
    obtain ⟨a, leftInputs⟩ := first.eligible (env.map (DiagramPullback.left f g))
      (fun guard => (parts guard).1)
    obtain ⟨b, rightInputs⟩ := second.eligible (env.map (DiagramPullback.right f g))
      (fun guard => (parts guard).2)
    let row : Row (f := f) (g := g) (x := x) (y := y) op := ⟨a, b, fun slot => by
      rw [leftInputs slot, rightInputs slot]
      exact (env slot).property.symm⟩
    exact ⟨row, fun slot => Subtype.ext (Prod.ext (leftInputs slot) (rightInputs slot))⟩
  reverse row guard := (holds_iff fx gy functional _).mpr
    ⟨first.reverse row.left guard, second.reverse row.right guard⟩

end DemandInterpretation.Pullback

end NatCubical.Glue.Sections.PrincipalMatching
