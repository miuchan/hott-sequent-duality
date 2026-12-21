import CubicalLexicalBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (Dimension)

mutual
  theorem ParallelType.subst {n d m e : Nat} {left right : LexicalType n d}
      (proof : ParallelType left right)
      (sigma : LexicalSubstitution n d m e) :
      ParallelType (left.subst sigma) (right.subst sigma) := by
    generalize source : left = original at proof ⊢
    cases proof with
    | name label => exact .name label
    | pi domain codomain => exact .pi (domain.subst sigma) (codomain.subst sigma.termBinder)
    | sigma domain codomain => exact .sigma (domain.subst sigma) (codomain.subst sigma.termBinder)
    | path family lower upper => exact .path (family.subst sigma.dimensionBinder) (lower.subst sigma) (upper.subst sigma)
  termination_by left.weight
  decreasing_by
    all_goals simp_wf
    all_goals try rw [source]
    all_goals try simp only [LexicalType.weight]
    all_goals omega

  theorem ParallelTerm.subst {n d m e : Nat} {left right : LexicalTerm n d}
      (proof : ParallelTerm left right)
      (sigma : LexicalSubstitution n d m e) :
      ParallelTerm (left.subst sigma) (right.subst sigma) := by
    generalize source : left = original at proof ⊢
    cases proof with
    | name label => exact .name label
    | «variable» index => exact ParallelTerm.refl (sigma.variable index)
    | lambda body => exact .lambda (body.subst sigma.termBinder)
    | apply fn arg => exact .apply (fn.subst sigma) (arg.subst sigma)
    | pair left right => exact .pair (left.subst sigma) (right.subst sigma)
    | first argument => exact .first (argument.subst sigma)
    | second argument => exact .second (argument.subst sigma)
    | pathAbstract body => exact .pathAbstract (body.subst sigma.dimensionBinder)
    | pathApply position path => exact .pathApply (position.subst sigma.dimension) (path.subst sigma)
    | glue base part => exact .glue (base.subst sigma) (part.subst sigma)
    | unglue operand => exact .unglue (operand.subst sigma)
    | annotate type operand => exact .annotate (type.subst sigma) (operand.subst sigma)
    | compose family cap walls => exact .compose (family.subst sigma.dimensionBinder) (cap.subst sigma) (walls.subst sigma)
    | betaLambda body argument =>
      simp only [LexicalTerm.subst]
      rw [LexicalTerm.subst_compose, LexicalSubstitution.singleTerm_thenDo, ← LexicalTerm.subst_compose]
      exact .betaLambda (body.subst sigma.termBinder) (argument.subst sigma)
    | betaAnnotatedLambda domain codomain body argument =>
      simp only [LexicalTerm.subst]
      rw [LexicalTerm.subst_compose, LexicalSubstitution.singleTerm_thenDo, ← LexicalTerm.subst_compose]
      exact .betaAnnotatedLambda (domain.subst sigma) (codomain.subst sigma.termBinder)
        (body.subst sigma.termBinder) (argument.subst sigma)
    | betaFirst first => exact .betaFirst (first.subst sigma)
    | betaAnnotatedFirst domain codomain first =>
      exact .betaAnnotatedFirst (domain.subst sigma)
        (codomain.subst sigma.termBinder) (first.subst sigma)
    | betaSecond second => exact .betaSecond (second.subst sigma)
    | betaAnnotatedSecond domain codomain second =>
      exact .betaAnnotatedSecond (domain.subst sigma)
        (codomain.subst sigma.termBinder) (second.subst sigma)
    | betaPath position body =>
      simp only [LexicalTerm.subst]
      rw [LexicalTerm.subst_compose, LexicalSubstitution.singleDimension_thenDo, ← LexicalTerm.subst_compose]
      exact .betaPath (position.subst sigma.dimension) (body.subst sigma.dimensionBinder)
    | betaAnnotatedPath family lower upper position body =>
      simp only [LexicalTerm.subst]
      rw [LexicalTerm.subst_compose, LexicalSubstitution.singleDimension_thenDo, ← LexicalTerm.subst_compose]
      exact .betaAnnotatedPath (family.subst sigma.dimensionBinder) (lower.subst sigma) (upper.subst sigma)
        (position.subst sigma.dimension) (body.subst sigma.dimensionBinder)
  termination_by left.weight
  decreasing_by
    all_goals simp_wf
    all_goals try rw [source]
    all_goals try simp only [LexicalType.weight, LexicalTerm.weight]
    all_goals omega

  theorem ParallelWalls.subst {n d m e : Nat} {left right : LexicalWalls n d}
      (proof : ParallelWalls left right)
      (sigma : LexicalSubstitution n d m e) :
      ParallelWalls (left.subst sigma) (right.subst sigma) := by
    generalize source : left = original at proof ⊢
    cases proof with
    | empty => exact .empty
    | extend guard line rest => exact .extend (guard.subst sigma.dimension) (line.subst sigma.dimensionBinder) (rest.subst sigma)
  termination_by left.weight
  decreasing_by
    all_goals simp_wf
    all_goals try rw [source]
    all_goals try simp only [LexicalWalls.weight]
    all_goals omega

end

/-- Two replacements on the same mixed scope agree on dimensions and
reduce in parallel at every ordinary variable. -/
structure ParallelSubstitution (sigma tau : LexicalSubstitution n d m e) : Prop where
  «variable» : ∀ index, ParallelTerm (sigma.variable index) (tau.variable index)
  dimension : sigma.dimension = tau.dimension

namespace ParallelSubstitution

theorem refl (sigma : LexicalSubstitution n d m e) : ParallelSubstitution sigma sigma :=
  ⟨fun index => ParallelTerm.refl (sigma.variable index), rfl⟩

theorem termBinder {sigma tau : LexicalSubstitution n d m e} (related : ParallelSubstitution sigma tau) :
    ParallelSubstitution sigma.termBinder tau.termBinder := by
  refine ⟨?_, related.dimension⟩
  intro index
  refine Fin.cases (.variable 0) (fun old => ?_) index
  simpa only [LexicalSubstitution.termBinder_succ, LexicalTerm.subst_renaming] using
    (related.variable old).subst (LexicalSubstitution.ofRenaming LexicalSubstitution.termWeakening)

theorem dimensionBinder {sigma tau : LexicalSubstitution n d m e} (related : ParallelSubstitution sigma tau) :
    ParallelSubstitution sigma.dimensionBinder tau.dimensionBinder := by
  refine ⟨?_, congrArg BoundSides.CubeSub.lift related.dimension⟩
  intro index
  simpa only [LexicalSubstitution.dimensionBinder_variable, LexicalTerm.subst_renaming] using
    (related.variable index).subst (LexicalSubstitution.ofRenaming LexicalSubstitution.dimensionWeakening)

theorem singleTerm {first next : LexicalTerm n d} (related : ParallelTerm first next) :
    ParallelSubstitution (LexicalSubstitution.singleTerm first) (LexicalSubstitution.singleTerm next) :=
  ⟨fun index => Fin.cases related (fun old => .variable old) index, rfl⟩

end ParallelSubstitution

mutual
  theorem ParallelType.substRelated {n d m e : Nat} {left right : LexicalType n d}
      (proof : ParallelType left right)
      {sigma tau : LexicalSubstitution n d m e} (related : ParallelSubstitution sigma tau) :
      ParallelType (left.subst sigma) (right.subst tau) := by
    generalize source : left = original at proof ⊢
    cases proof with
    | name label => exact .name label
    | pi domain codomain => exact .pi (domain.substRelated related) (codomain.substRelated related.termBinder)
    | sigma domain codomain => exact .sigma (domain.substRelated related) (codomain.substRelated related.termBinder)
    | path family lower upper => exact .path (family.substRelated related.dimensionBinder) (lower.substRelated related) (upper.substRelated related)
  termination_by left.weight
  decreasing_by
    all_goals simp_wf
    all_goals try rw [source]
    all_goals try simp only [LexicalType.weight]
    all_goals omega

  theorem ParallelTerm.substRelated {n d m e : Nat} {left right : LexicalTerm n d}
      (proof : ParallelTerm left right)
      {sigma tau : LexicalSubstitution n d m e} (related : ParallelSubstitution sigma tau) :
      ParallelTerm (left.subst sigma) (right.subst tau) := by
    generalize source : left = original at proof ⊢
    cases proof with
    | name label => exact .name label
    | «variable» index => exact related.variable index
    | lambda body => exact .lambda (body.substRelated related.termBinder)
    | apply fn arg => exact .apply (fn.substRelated related) (arg.substRelated related)
    | pair left right => exact .pair (left.substRelated related) (right.substRelated related)
    | first argument => exact .first (argument.substRelated related)
    | second argument => exact .second (argument.substRelated related)
    | pathAbstract body => exact .pathAbstract (body.substRelated related.dimensionBinder)
    | pathApply position path =>
      simp only [LexicalTerm.subst, ← related.dimension]
      exact .pathApply (position.subst sigma.dimension) (path.substRelated related)
    | glue base part => exact .glue (base.substRelated related) (part.substRelated related)
    | unglue operand => exact .unglue (operand.substRelated related)
    | annotate type operand => exact .annotate (type.substRelated related) (operand.substRelated related)
    | compose family cap walls => exact .compose (family.substRelated related.dimensionBinder) (cap.substRelated related) (walls.substRelated related)
    | betaLambda body argument =>
      simp only [LexicalTerm.subst]
      rw [LexicalTerm.subst_compose, LexicalSubstitution.singleTerm_thenDo, ← LexicalTerm.subst_compose]
      exact .betaLambda (body.substRelated related.termBinder) (argument.substRelated related)
    | betaAnnotatedLambda domain codomain body argument =>
      simp only [LexicalTerm.subst]
      rw [LexicalTerm.subst_compose, LexicalSubstitution.singleTerm_thenDo, ← LexicalTerm.subst_compose]
      exact .betaAnnotatedLambda (domain.subst sigma) (codomain.subst sigma.termBinder)
        (body.substRelated related.termBinder) (argument.substRelated related)
    | betaFirst first => exact .betaFirst (first.substRelated related)
    | betaAnnotatedFirst domain codomain first =>
      exact .betaAnnotatedFirst (domain.subst sigma)
        (codomain.subst sigma.termBinder) (first.substRelated related)
    | betaSecond second => exact .betaSecond (second.substRelated related)
    | betaAnnotatedSecond domain codomain second =>
      exact .betaAnnotatedSecond (domain.subst sigma)
        (codomain.subst sigma.termBinder) (second.substRelated related)
    | betaPath position body =>
      simp only [LexicalTerm.subst]
      rw [related.dimension]
      rw [LexicalTerm.subst_compose, LexicalSubstitution.singleDimension_thenDo, ← LexicalTerm.subst_compose]
      exact .betaPath (position.subst tau.dimension) (body.substRelated related.dimensionBinder)
    | betaAnnotatedPath family lower upper position body =>
      simp only [LexicalTerm.subst]
      rw [related.dimension]
      rw [LexicalTerm.subst_compose, LexicalSubstitution.singleDimension_thenDo, ← LexicalTerm.subst_compose]
      exact .betaAnnotatedPath (family.subst sigma.dimensionBinder) (lower.subst sigma) (upper.subst sigma)
        (position.subst tau.dimension) (body.substRelated related.dimensionBinder)
  termination_by left.weight
  decreasing_by
    all_goals simp_wf
    all_goals try rw [source]
    all_goals try simp only [LexicalType.weight, LexicalTerm.weight]
    all_goals omega

  theorem ParallelWalls.substRelated {n d m e : Nat} {left right : LexicalWalls n d}
      (proof : ParallelWalls left right)
      {sigma tau : LexicalSubstitution n d m e} (related : ParallelSubstitution sigma tau) :
      ParallelWalls (left.subst sigma) (right.subst tau) := by
    generalize source : left = original at proof ⊢
    cases proof with
    | empty => exact .empty
    | extend guard line rest =>
      simp only [LexicalWalls.subst, ← related.dimension]
      exact .extend (guard.subst sigma.dimension) (line.substRelated related.dimensionBinder) (rest.substRelated related)
  termination_by left.weight
  decreasing_by
    all_goals simp_wf
    all_goals try rw [source]
    all_goals try simp only [LexicalWalls.weight]
    all_goals omega

end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
