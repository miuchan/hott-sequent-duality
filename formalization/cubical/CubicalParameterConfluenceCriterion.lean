import CubicalParameterContextPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open NatCubical.SimpleFunctions (ReductionPath ReductionJoin)

/-- Acceptance supplies an actual elaboration in every written
operand scope, including dependent wall scopes. -/
theorem accepted_operand {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {term : ParameterRaw scope} {input : Typed scope} (accepted : ParameterElaborates registry term input) :
    ∀ index : Fin term.layer.1.arity, ∃ item, ParameterElaborates registry (term.layer.2 index) item := by
  cases accepted with
  | given => intro index; exact index.elim0
  | «variable» => intro index; exact index.elim0
  | lambda _ body => intro _; exact ⟨_, body⟩
  | first _ _ item _ => intro _; exact ⟨_, item⟩
  | second _ _ item _ => intro _; exact ⟨_, item⟩
  | substitute _ _ item => intro _; exact ⟨_, item⟩
  | ascribe _ item _ => intro _; exact ⟨_, item⟩
  | pathAbstract body => intro _; exact ⟨_, body⟩
  | pathApply _ item _ => intro _; exact ⟨_, item⟩
  | unglue item _ => intro _; exact ⟨_, item⟩
  | apply _ _ function argument _ _ =>
    intro index
    cases index using Fin.cases with
    | zero => exact ⟨_, function⟩
    | succ _ => exact ⟨_, argument⟩
  | pair _ _ left right _ _ =>
    intro index
    cases index using Fin.cases with
    | zero => exact ⟨_, left⟩
    | succ _ => exact ⟨_, right⟩
  | glue _ _ base part _ _ _ =>
    intro index
    cases index using Fin.cases with
    | zero => exact ⟨_, base⟩
    | succ _ => exact ⟨_, part⟩
  | ascribeRussell _ _ code item _ _ =>
    intro index
    cases index using Fin.cases with
    | zero => exact ⟨_, code⟩
    | succ _ => exact ⟨_, item⟩
  | pathAbstractAt _ lower upper body _ _ _ _ =>
    intro index
    cases index using Fin.cases with
    | zero => exact ⟨_, lower⟩
    | succ next =>
      cases next using Fin.cases with
      | zero => exact ⟨_, upper⟩
      | succ _ => exact ⟨_, body⟩
  | compose _ cap walls _ _ _ =>
    intro index
    cases index using Fin.cases with
    | zero => exact ⟨_, cap⟩
    | succ row => exact ⟨_, walls row⟩

theorem operand_reductionSize_lt {context : Presheaf.{0}} {scope : Telescope context count}
    (term : ParameterRaw scope) (index : Fin term.layer.1.arity) :
    (term.layer.2 index).reductionSize < term.reductionSize := by
  cases term with
  | given => exact index.elim0
  | «variable» => exact index.elim0
  | compose written cap walls =>
    cases index using Fin.cases with
    | zero =>
      change cap.reductionSize < (ParameterRaw.compose written cap walls).reductionSize
      simp only [reductionSize]
      omega
    | succ row => exact wall_reductionSize_lt written cap walls row
  | pathAbstractAt written lower upper body =>
    cases index using Fin.cases with
    | zero =>
      change lower.reductionSize < (ParameterRaw.pathAbstractAt written lower upper body).reductionSize
      simp only [reductionSize]
      omega
    | succ next =>
      cases next using Fin.cases with
      | zero =>
        change upper.reductionSize < (ParameterRaw.pathAbstractAt written lower upper body).reductionSize
        simp only [reductionSize]
        omega
      | succ _ =>
        change body.reductionSize < (ParameterRaw.pathAbstractAt written lower upper body).reductionSize
        simp only [reductionSize]
        omega
  | apply head tail function argument =>
    cases index using Fin.cases with
    | zero =>
      change function.reductionSize < (ParameterRaw.apply head tail function argument).reductionSize
      simp only [reductionSize]
      omega
    | succ _ =>
      change argument.reductionSize < (ParameterRaw.apply head tail function argument).reductionSize
      simp only [reductionSize]
      omega
  | pair head tail left right =>
    cases index using Fin.cases with
    | zero =>
      change left.reductionSize < (ParameterRaw.pair head tail left right).reductionSize
      simp only [reductionSize]
      omega
    | succ _ =>
      change right.reductionSize < (ParameterRaw.pair head tail left right).reductionSize
      simp only [reductionSize]
      omega
  | glue formed test base part =>
    cases index using Fin.cases with
    | zero =>
      change base.reductionSize < (ParameterRaw.glue formed test base part).reductionSize
      simp only [reductionSize]
      omega
    | succ _ =>
      change part.reductionSize < (ParameterRaw.glue formed test base part).reductionSize
      simp only [reductionSize]
      omega
  | ascribeRussell formed meaning code value =>
    cases index using Fin.cases with
    | zero =>
      change code.reductionSize < (ParameterRaw.ascribeRussell formed meaning code value).reductionSize
      simp only [reductionSize]
      omega
    | succ _ =>
      change value.reductionSize < (ParameterRaw.ascribeRussell formed meaning code value).reductionSize
      simp only [reductionSize]
      omega
  | _ => simp only [layer, reductionSize]; omega

/-- A root peak has at least one principal branch. This includes
root/root overlaps and overlaps between a root and its descendants. -/
def CheckedRootPeaksJoin (registry : Conversions) (rule : RootRule) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {source left right : ParameterRaw scope} {input : Typed scope},
    ParameterElaborates registry source input → rule.moves source left → ContextStep rule source right →
      ReductionJoin (ContextStep rule) left right

private theorem localAtSize {registry : Conversions} {rule : RootRule}
    (rootPeaks : CheckedRootPeaksJoin registry rule) :
    ∀ size, ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {source left right : ParameterRaw scope} {input : Typed scope},
      source.reductionSize = size → ParameterElaborates registry source input →
        ContextStep rule source left → ContextStep rule source right → ReductionJoin (ContextStep rule) left right := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size earlier =>
    intro _ _ _ source left right input sized accepted toLeft toRight
    rcases toLeft.root_or_operand with root | ⟨i, leftOperand, leftMove, rfl⟩
    · exact rootPeaks accepted root toRight
    rcases toRight.root_or_operand with root | ⟨j, rightOperand, rightMove, rfl⟩
    · exact (rootPeaks accepted root toLeft).symm
    by_cases same : i = j
    · subst j
      obtain ⟨inner, checked⟩ := accepted_operand accepted i
      have smaller : (source.layer.2 i).reductionSize < size :=
        sized ▸ operand_reductionSize_lt source i
      obtain ⟨value, first, second⟩ := earlier _ smaller rfl checked leftMove rightMove
      exact ⟨source.layer.1.build (Operator.replace source.layer.2 i value),
        source.layer.1.replacePaths source.layer.2 i first,
        source.layer.1.replacePaths source.layer.2 i second⟩
    · obtain ⟨term, first, second⟩ :=
        source.layer.1.independentDiamond source.layer.2 same leftMove rightMove
      exact ⟨term, .single first, .single second⟩

/-- The only local peaks still to check are the ones with a rule at
the root. Disjoint child reductions commute and same-child peaks
reduce to the smaller accepted operand. -/
theorem checkedLocalJoin {registry : Conversions} {rule : RootRule}
    (rootPeaks : CheckedRootPeaksJoin registry rule)
    {context : Presheaf.{0}} {scope : Telescope context count} {source left right : ParameterRaw scope}
    {input : Typed scope} (accepted : ParameterElaborates registry source input)
    (toLeft : ContextStep rule source left) (toRight : ContextStep rule source right) :
    ReductionJoin (ContextStep rule) left right :=
  localAtSize rootPeaks source.reductionSize rfl accepted toLeft toRight

private abbrev CheckedTerm {context : Presheaf.{0}} (registry : Conversions) (scope : Telescope context count) :=
  {term : ParameterRaw scope // ∃ reading, ParameterElaborates registry term reading}

private abbrev CheckedStep {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (rule : RootRule) (first next : CheckedTerm registry scope) : Prop :=
  ContextStep rule first.val next.val

private theorem liftAcceptedPath {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {rule : RootRule} {first next : ParameterRaw scope}
    (checks : CheckPreserving rule registry) (path : ContextSteps rule first next) :
    ∀ startRead : (∃ item, ParameterElaborates registry first item),
      ∃ endRead : (∃ item, ParameterElaborates registry next item),
        ReductionPath (CheckedStep registry rule) ⟨first, startRead⟩ ⟨next, endRead⟩ := by
  induction path with
  | refl =>
    intro startRead
    exact ⟨startRead, .refl _⟩
  | more step _ ih =>
    intro startRead
    obtain ⟨_, accepted⟩ := startRead
    obtain ⟨_, middleRead, _⟩ := step.preserve checks accepted
    obtain ⟨endRead, tail⟩ := ih ⟨_, middleRead⟩
    exact ⟨endRead, .more step tail⟩

def CheckedConfluent (registry : Conversions) (rule : RootRule) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {source left right : ParameterRaw scope} {input : Typed scope},
    ParameterElaborates registry source input → ContextSteps rule source left →
      ContextSteps rule source right → ReductionJoin (ContextStep rule) left right

/-- For size-decreasing, check-preserving principal rules, checked
confluence is equivalent to joining the peaks that touch a root.
Newman's lemma applies on the subtype of accepted terms, and the
operand theorem accounts for all other local peaks. -/
theorem checkedConfluence_iff_root_peaks {registry : Conversions} {rule : RootRule}
    (checks : CheckPreserving rule registry) (decreases : RootDecreasing rule) :
    CheckedConfluent registry rule ↔ CheckedRootPeaksJoin registry rule := by
  constructor
  · intro confluent _ _ _ _ _ _ _ accepted principal other
    exact confluent accepted (.single (.root principal)) (.single other)
  · intro rootPeaks context count scope source left right input accepted leftTrace rightTrace
    have startRead : ∃ item, ParameterElaborates registry source item := ⟨input, accepted⟩
    obtain ⟨leftRead, checkedLeft⟩ := liftAcceptedPath checks leftTrace startRead
    obtain ⟨rightRead, checkedRight⟩ := liftAcceptedPath checks rightTrace startRead
    have terminates : WellFounded (fun next first : CheckedTerm registry scope => CheckedStep registry rule first next) :=
      Subrelation.wf (fun move => ContextStep.decreases move decreases)
        (measure (fun term : CheckedTerm registry scope => term.val.reductionSize)).wf
    have joins : ∀ {first a b : CheckedTerm registry scope},
        CheckedStep registry rule first a → CheckedStep registry rule first b →
          ReductionJoin (CheckedStep registry rule) a b := by
      intro first a b moveA moveB
      obtain ⟨reading, readable⟩ := first.property
      obtain ⟨join, fromA, fromB⟩ := checkedLocalJoin rootPeaks readable moveA moveB
      obtain ⟨joinRead, pathA⟩ := liftAcceptedPath checks fromA a.property
      obtain ⟨_, pathB⟩ := liftAcceptedPath checks fromB b.property
      exact ⟨⟨join, joinRead⟩, pathA, pathB⟩
    obtain ⟨common, branchLeft, branchRight⟩ := ReductionPath.newman terminates joins checkedLeft checkedRight
    exact ⟨common.val, branchLeft.lift Subtype.val (fun move => .single move),
      branchRight.lift Subtype.val (fun move => .single move)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
