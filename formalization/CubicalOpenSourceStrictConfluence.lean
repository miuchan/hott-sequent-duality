import CubicalOpenSourceStrictAction
import CubicalContextualMixedPeaks

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open SimpleFunctions (ReductionPath ReductionJoin)

variable {Γ : List Family} {family binder : Family}

private theorem rootArgument {first next : OpenExpr Γ binder d}
    (move : SourceCutStep first next) (strict : first.Strict) (body : OpenExpr (binder :: Γ) family d) :
    ReductionJoin SourceCutStep (first.strictCutReduct body) (next.cut body) :=
  ⟨next.strictCutReduct body, OpenExpr.argument_peak_strict move strict body, .single (.principal next body)⟩

private theorem rootBody (argument : OpenExpr Γ binder d) (strictArg : argument.Strict)
    {first next : OpenExpr (binder :: Γ) family d} (move : SourceCutStep first next) (strictBody : first.Strict) :
    ReductionJoin SourceCutStep (argument.strictCutReduct first) (argument.cut next) :=
  ⟨argument.strictCutReduct next, .single (OpenExpr.body_peak_strict argument strictArg move strictBody),
    .single (.principal argument next)⟩

mutual

theorem SourceCutStep.strict_local_peak : ∀ {Γ family d} {source first next : OpenExpr Γ family d},
    (left : SourceCutStep source first) → SourceCutStep source next → source.Strict →
    ReductionJoin SourceCutStep first next
  | _, _, _, _, _, _, .principal argument body, right, strict => by
    cases right with
    | principal _ _ => exact ReductionJoin.refl _ _
    | cutArgument _ inside => exact rootArgument inside strict.1 body
    | cutBody _ inside => exact rootBody argument strict.1 inside strict.2
  | _, _, _, _, _, _, .unary rule inside, right, strict => by
    cases right with
    | unary _ other =>
      exact ReductionJoin.map (OpenExpr.unary rule) (SourceCutStep.unary rule)
        (inside.strict_local_peak other strict)
  | _, _, _, _, _, _, .binaryLeft rule rightTerm inside, right, strict => by
    cases right with
    | binaryLeft _ _ other =>
      exact ReductionJoin.map (fun term => OpenExpr.binary rule term rightTerm)
        (SourceCutStep.binaryLeft rule rightTerm) (inside.strict_local_peak other strict.1)
    | binaryRight _ _ other =>
      exact ⟨_, .single (SourceCutStep.binaryRight rule _ other), .single (SourceCutStep.binaryLeft rule _ inside)⟩
  | _, _, _, _, _, _, .binaryRight rule leftTerm inside, right, strict => by
    cases right with
    | binaryLeft _ _ other =>
      exact ⟨_, .single (SourceCutStep.binaryLeft rule _ other), .single (SourceCutStep.binaryRight rule _ inside)⟩
    | binaryRight _ _ other =>
      exact ReductionJoin.map (OpenExpr.binary rule leftTerm) (SourceCutStep.binaryRight rule leftTerm)
        (inside.strict_local_peak other strict.2)
  | _, _, _, _, _, _, .cap base sides inside, right, strict => by
    cases right with
    | cap _ _ other =>
      exact ReductionJoin.map (fun term => OpenExpr.compose base term sides) (SourceCutStep.cap base sides)
        (inside.strict_local_peak other strict.2.1)
    | sides _ _ other =>
      exact ⟨_, .single (SourceCutStep.sides base _ other), .single (SourceCutStep.cap base _ inside)⟩
  | _, _, _, _, _, _, .sides base cap inside, right, strict => by
    cases right with
    | cap _ _ other =>
      exact ⟨_, .single (SourceCutStep.cap base _ other), .single (SourceCutStep.sides base _ inside)⟩
    | sides _ _ other =>
      exact ReductionJoin.map (OpenExpr.compose base cap) (SourceCutStep.sides base cap)
        (inside.strict_local_peak other strict.2.2)
  | _, _, _, _, _, _, .points base inside, right, strict => by
    cases right with
    | points _ other =>
      exact ReductionJoin.map (OpenExpr.system base) (SourceCutStep.points base)
        (inside.strict_local_peak other strict.2)
  | _, _, _, _, _, _, .cutArgument body inside, right, strict => by
    cases right with
    | principal _ _ => exact (rootArgument inside strict.1 body).symm
    | cutArgument _ other =>
      exact ReductionJoin.map (fun term => OpenExpr.cut term body) (SourceCutStep.cutArgument body)
        (inside.strict_local_peak other strict.1)
    | cutBody _ other =>
      exact ⟨_, .single (SourceCutStep.cutBody _ other), .single (SourceCutStep.cutArgument _ inside)⟩
  | _, _, _, _, _, _, .cutBody argument inside, right, strict => by
    cases right with
    | principal _ _ => exact (rootBody argument strict.1 inside strict.2).symm
    | cutArgument _ other =>
      exact ⟨_, .single (SourceCutStep.cutArgument _ other), .single (SourceCutStep.cutBody _ inside)⟩
    | cutBody _ other =>
      exact ReductionJoin.map (OpenExpr.cut argument) (SourceCutStep.cutBody argument)
        (inside.strict_local_peak other strict.2)

theorem SourceLineCutStep.strict_local_peak : ∀ {Γ family d} {source first next : OpenLines Γ family d},
    (left : SourceLineCutStep source first) → SourceLineCutStep source next → source.Strict →
    ReductionJoin SourceLineCutStep first next
  | _, _, _, _, _, _, .head guard tail inside, right, strict => by
    cases right with
    | head _ _ other =>
      exact ReductionJoin.map (fun term => OpenLines.cons guard term tail) (SourceLineCutStep.head guard tail)
        (inside.strict_local_peak other strict.1)
    | tail _ _ other =>
      exact ⟨_, .single (SourceLineCutStep.tail guard _ other), .single (SourceLineCutStep.head guard _ inside)⟩
  | _, _, _, _, _, _, .tail guard body inside, right, strict => by
    cases right with
    | head _ _ other =>
      exact ⟨_, .single (SourceLineCutStep.head guard _ other), .single (SourceLineCutStep.tail guard _ inside)⟩
    | tail _ _ other =>
      exact ReductionJoin.map (OpenLines.cons guard body) (SourceLineCutStep.tail guard body)
        (inside.strict_local_peak other strict.2)

theorem SourcePointCutStep.strict_local_peak : ∀ {Γ family d} {source first next : OpenPoints Γ family d},
    (left : SourcePointCutStep source first) → SourcePointCutStep source next → source.Strict →
    ReductionJoin SourcePointCutStep first next
  | _, _, _, _, _, _, .head guard tail inside, right, strict => by
    cases right with
    | head _ _ other =>
      exact ReductionJoin.map (fun term => OpenPoints.cons guard term tail) (SourcePointCutStep.head guard tail)
        (inside.strict_local_peak other strict.1)
    | tail _ _ other =>
      exact ⟨_, .single (SourcePointCutStep.tail guard _ other), .single (SourcePointCutStep.head guard _ inside)⟩
  | _, _, _, _, _, _, .tail guard branch inside, right, strict => by
    cases right with
    | head _ _ other =>
      exact ⟨_, .single (SourcePointCutStep.head guard _ other), .single (SourcePointCutStep.tail guard _ inside)⟩
    | tail _ _ other =>
      exact ReductionJoin.map (OpenPoints.cons guard branch) (SourcePointCutStep.tail guard branch)
        (inside.strict_local_peak other strict.2)

end

private abbrev StrictTerm (Γ : List Family) (family : Family) (d : Nat) :=
  {term : OpenExpr Γ family d // term.Strict}

private abbrev StrictStep (before after : StrictTerm Γ family d) : Prop :=
  SourceCutStep before.val after.val

private theorem strict_wf :
    WellFounded (fun next before : StrictTerm Γ family d => StrictStep before next) :=
  InvImage.wf Subtype.val SourceCutStep.stronglyNormalizing

private theorem lift_path {before after : OpenExpr Γ family d} (path : SourceCutSteps before after)
    (strict : before.Strict) :
    ∃ strictAfter : after.Strict, ReductionPath StrictStep ⟨before, strict⟩ ⟨after, strictAfter⟩ := by
  induction path with
  | refl => exact ⟨strict, .refl _⟩
  | more move _ ih =>
    obtain ⟨strictAfter, rest⟩ := ih (move.strict_target strict)
    exact ⟨strictAfter, .more move rest⟩

private theorem strict_peak {source left right : StrictTerm Γ family d}
    (first : StrictStep source left) (second : StrictStep source right) :
    ReductionJoin StrictStep left right := by
  obtain ⟨join, fromLeft, fromRight⟩ := first.strict_local_peak second source.property
  obtain ⟨strict, l⟩ := lift_path fromLeft left.property
  obtain ⟨_, r⟩ := lift_path fromRight right.property
  exact ⟨⟨join, strict⟩, l, r⟩

/-- Every two source reductions from strict syntax reach a common
written expression. The proof uses Newman on the strict subtype. -/
theorem sourceCut_confluent_strict {source left right : OpenExpr Γ family d}
    (strict : source.Strict) (first : SourceCutSteps source left) (next : SourceCutSteps source right) :
    ReductionJoin SourceCutStep left right := by
  obtain ⟨leftStrict, firstPath⟩ := lift_path first strict
  obtain ⟨rightStrict, nextPath⟩ := lift_path next strict
  obtain ⟨join, l, r⟩ := ReductionPath.newman strict_wf strict_peak firstPath nextPath
  exact ⟨join.val, l.lift Subtype.val (fun move => .single move), r.lift Subtype.val (fun move => .single move)⟩

theorem sourceCut_normal_unique_strict {source result : OpenExpr Γ family d}
    (strict : source.Strict) (path : SourceCutSteps source result) (normal : result.cutFree = true) :
    source.eliminateSourceCuts.normal = result := by
  let computed := source.eliminateSourceCuts
  obtain ⟨join, fromComputed, fromResult⟩ := sourceCut_confluent_strict strict computed.steps path
  exact (fromComputed.eq_of_normal ((computed.normal.cutFree_iff_terminal).mp computed.cutFree)).trans
    (fromResult.eq_of_normal ((result.cutFree_iff_terminal).mp normal)).symm

end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
