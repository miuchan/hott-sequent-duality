import CubicalLexicalDirectAnnotationConversion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

/-- The source has both independently specified principal and
annotation roots at its actual compatible positions. -/
def mixedSourceRules (core : RootRelation) : RootRelation :=
  ⟨fun first next => core.moves first next ∨ AnnotationRoot first next⟩

theorem ContextStep.splitRootUnion {left right : RootRelation} {first next : CutSource scope decls}
    (move : ContextStep ⟨fun source target => left.moves source target ∨ right.moves source target⟩ first next) :
    ContextStep left first next ∨ ContextStep right first next := by
  induction move with
  | root candidate => exact candidate.imp ContextStep.root ContextStep.root
  | ascribeBuilt type _ ih => exact ih.imp (ContextStep.ascribeBuilt type) (ContextStep.ascribeBuilt type)
  | ascribeBuiltCode code _ ih => exact ih.imp (ContextStep.ascribeBuiltCode code) (ContextStep.ascribeBuiltCode code)
  | cut ctx _ ih => exact ih.imp (ContextStep.cut ctx) (ContextStep.cut ctx)
  | lambda head _ ih => exact ih.imp (ContextStep.lambda head) (ContextStep.lambda head)
  | applyFn arg _ ih => exact ih.imp (ContextStep.applyFn arg) (ContextStep.applyFn arg)
  | applyArg fn _ ih => exact ih.imp (ContextStep.applyArg fn) (ContextStep.applyArg fn)
  | pairLeft head tail right _ ih => exact ih.imp (ContextStep.pairLeft head tail right) (ContextStep.pairLeft head tail right)
  | pairRight head tail left _ ih => exact ih.imp (ContextStep.pairRight head tail left) (ContextStep.pairRight head tail left)
  | first _ ih => exact ih.imp ContextStep.first ContextStep.first
  | second _ ih => exact ih.imp ContextStep.second ContextStep.second
  | pathAbstract _ ih => exact ih.imp ContextStep.pathAbstract ContextStep.pathAbstract
  | pathLower family upper body _ ih =>
    exact ih.imp (ContextStep.pathLower family upper body) (ContextStep.pathLower family upper body)
  | pathUpper family lower body _ ih =>
    exact ih.imp (ContextStep.pathUpper family lower body) (ContextStep.pathUpper family lower body)
  | pathBody family lower upper _ ih =>
    exact ih.imp (ContextStep.pathBody family lower upper) (ContextStep.pathBody family lower upper)
  | pathApply position _ ih => exact ih.imp (ContextStep.pathApply position) (ContextStep.pathApply position)
  | glueBase formed part _ ih => exact ih.imp (ContextStep.glueBase formed part) (ContextStep.glueBase formed part)
  | gluePart formed base _ ih => exact ih.imp (ContextStep.gluePart formed base) (ContextStep.gluePart formed base)
  | unglue _ ih => exact ih.imp ContextStep.unglue ContextStep.unglue
  | composeCap family guards walls _ ih =>
    exact ih.imp (ContextStep.composeCap family guards walls) (ContextStep.composeCap family guards walls)
  | composeWall family cap guards index _ others ih =>
    exact ih.imp (fun step => .composeWall family cap guards index step others)
      (fun step => .composeWall family cap guards index step others)

theorem ContextStep.splitMixedSource {core : RootRelation} {first next : CutSource scope decls}
    (move : ContextStep (mixedSourceRules core) first next) :
    ContextStep core first next ∨ ContextStep annotationRules first next :=
  ContextStep.splitRootUnion move

theorem ContextStep.annotation_preorder_eq {first next : CutSource scope decls}
    (move : ContextStep annotationRules first next) : first.preorderWord = next.preorderWord := by
  induction move with
  | root candidate =>
    cases (show AnnotationRoot _ _ from candidate) <;> rfl
  | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
    have rows : (fun i => (before i).preorderWord) = (fun i => (after i).preorderWord) := by
      funext i
      by_cases selected : i = index
      · subst i
        exact ih
      · exact congrArg preorderWord (others i selected)
    simp only [preorderWord, rows]
  | _ => simp_all only [preorderWord]

theorem ContextStep.annotation_lexRank_eq {first next : CutSource scope decls}
    (move : ContextStep annotationRules first next) : first.lexRank = next.lexRank := by
  have same := move.annotation_preorder_eq
  exact Prod.ext
    ((preorderWord_length first).symm.trans ((congrArg List.length same).trans (preorderWord_length next)))
    (congrArg preorderValue same)

theorem normalizeAnnotations_lexRank (written : CutSource scope decls) :
    written.normalizeAnnotations.lexRank = written.lexRank := by
  have preserves {before after : CutSource scope decls} (moves : AnnotationSteps before after) :
      before.lexRank = after.lexRank := by
    induction moves with
    | refl => rfl
    | more edge _ rest => exact edge.annotation_lexRank_eq.trans rest
  exact (preserves (normalizeAnnotations_reaches written)).symm

def mixedSourceRank (written : CutSource scope decls) : (Nat × Nat) × Nat :=
  (written.lexRank, written.annotationWeight)

/-- The principal rules descend in the first two components. Written
annotation contractions leave both fixed and descend in the last. -/
theorem ContextStep.mixedSource_decreases {core : RootRelation} (decreases : RootLexDecreasing core)
    {first next : CutSource scope decls} (move : ContextStep (mixedSourceRules core) first next) :
    Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt next.mixedSourceRank first.mixedSourceRank := by
  rcases move.splitMixedSource with term | annotation
  · exact .left _ _ (term.decreasesLex decreases).toProdLex
  · change Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt (next.lexRank, next.annotationWeight)
      (first.lexRank, first.annotationWeight)
    rw [annotation.annotation_lexRank_eq]
    exact .right _ annotation.annotation_decreases

theorem mixedSource_stronglyNormalizing {core : RootRelation} (decreases : RootLexDecreasing core) :
    WellFounded (fun next first : CutSource scope decls => ContextStep (mixedSourceRules core) first next) :=
  Subrelation.wf (fun move => move.mixedSource_decreases decreases)
    (InvImage.wf mixedSourceRank (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel).wf)

private theorem AnnotationRoot.canonicalCosts {first next : CutSource scope decls} (move : AnnotationRoot first next) :
    ascriptionCost writtenFormationRank next ≤ ascriptionCost writtenFormationRank first ∧
      next.betaScriptCost = first.betaScriptCost := by
  cases move with
  | ascribeBuilt body inner =>
    exact ⟨Nat.add_le_add_left (Nat.le_of_lt (SyntaxKey.exprNumber_step_lt inner)) _, rfl⟩
  | _ => exact ⟨Nat.le_refl _, rfl⟩

private theorem wallWeight_update_le {arity : Nat} {before after : Fin arity → Nat} (index : Fin arity)
    (atRow : after index ≤ before index) (others : ∀ j, j ≠ index → before j = after j) :
    wallWeight after ≤ wallWeight before := by
  rcases Nat.lt_or_eq_of_le atRow with less | equal
  · exact Nat.le_of_lt (wallWeight_lt_at index less others)
  · have rows : before = after := by
      funext j
      by_cases picked : j = index
      · subst j
        exact equal.symm
      · exact others j picked
    rw [rows]
    exact Nat.le_refl _

theorem ContextStep.annotation_canonicalCosts {first next : CutSource scope decls}
    (move : ContextStep annotationRules first next) :
    ascriptionCost writtenFormationRank next ≤ ascriptionCost writtenFormationRank first ∧
      next.betaScriptCost = first.betaScriptCost := by
  induction move with
  | root chosen => exact (show AnnotationRoot _ _ from chosen).canonicalCosts
  | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
    have costs := wallWeight_update_le index ih.1
      (fun j different => congrArg (ascriptionCost writtenFormationRank) (others j different))
    have scripts : (fun j => (after j).betaScriptCost) = fun j => (before j).betaScriptCost := by
      funext j
      by_cases picked : j = index
      · subst j
        exact ih.2
      · exact congrArg betaScriptCost (others j picked).symm
    exact ⟨Nat.add_le_add_left costs _, by simp only [betaScriptCost, scripts]⟩
  | _ =>
    simp only [ascriptionCost, betaScriptCost] at *
    omega

def fullMixedRank (term : CutSource scope decls) : (((Nat × Nat) × Nat) × Nat) × Nat :=
  (canonicalOrdinaryRank writtenFormationRank term, term.annotationWeight)

/-- The whole existing canonical reduction, including alias
orientation, beta script reduction, and the identity-fusion bridge,
admits the written annotation contractions on the same source.
The old four components retain priority over annotation weight. -/
theorem ContextStep.fullMixedRank_decreases {host : Host} {first next : CutSource scope decls}
    (move : ContextStep (mixedSourceRules (canonicalSourceWithFusionBridge host)) first next) :
    Prod.Lex (Prod.Lex (Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt) Nat.lt) Nat.lt
      next.fullMixedRank first.fullMixedRank := by
  rcases move.splitMixedSource with principal | annotation
  · exact .left _ _ principal.identityFusionRank_decreases
  · obtain ⟨costs, scripts⟩ := annotation.annotation_canonicalCosts
    rcases Nat.lt_or_eq_of_le costs with less | equal
    · change Prod.Lex _ Nat.lt (canonicalOrdinaryRank writtenFormationRank next, next.annotationWeight)
        (canonicalOrdinaryRank writtenFormationRank first, first.annotationWeight)
      apply Prod.Lex.left
      change Prod.Lex _ Nat.lt ((next.lexRank, ascriptionCost writtenFormationRank next), next.betaScriptCost)
        ((first.lexRank, ascriptionCost writtenFormationRank first), first.betaScriptCost)
      apply Prod.Lex.left
      rw [annotation.annotation_lexRank_eq]
      exact .right _ less
    · have oldRank : canonicalOrdinaryRank writtenFormationRank next = canonicalOrdinaryRank writtenFormationRank first :=
        Prod.ext (Prod.ext annotation.annotation_lexRank_eq.symm equal) scripts
      change Prod.Lex _ Nat.lt (canonicalOrdinaryRank writtenFormationRank next, next.annotationWeight)
        (canonicalOrdinaryRank writtenFormationRank first, first.annotationWeight)
      rw [oldRank]
      exact .right _ annotation.annotation_decreases

theorem fullMixedSource_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (mixedSourceRules (canonicalSourceWithFusionBridge host)) first next) :=
  Subrelation.wf (fun move => move.fullMixedRank_decreases)
    (InvImage.wf fullMixedRank (Prod.lex (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)
      Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

abbrev CanonicalAnnotations (scope : Telescope context count) (decls : VariableDeclarations scope) :=
  { written : CutSource scope decls // written.normalizeAnnotations = written }

def annotationProjection (written : CutSource scope decls) : CanonicalAnnotations scope decls :=
  ⟨written.normalizeAnnotations, normalizeAnnotations_idempotent written⟩

theorem annotationProjection_eq_iff {first next : CutSource scope decls} :
    annotationProjection first = annotationProjection next ↔ SourceConversion annotationRules first next := by
  rw [annotationConversion_iff]
  exact ⟨fun same => congrArg Subtype.val same, fun same => Subtype.ext same⟩

/-- A projected step has an actual checked contextual witness in
some spelling of its source annotation class. -/
inductive ProjectedStep (core : RootRelation) : CanonicalAnnotations scope decls → CanonicalAnnotations scope decls → Prop
  | checked {first next : CutSource scope decls} :
      ContextStep core first next → ProjectedStep core (annotationProjection first) (annotationProjection next)

abbrev ProjectedConversion (core : RootRelation) (first next : CanonicalAnnotations scope decls) :=
  ReductionPath (fun before after => ProjectedStep core before after ∨ ProjectedStep core after before) first next

abbrev ProjectedSteps (core : RootRelation) := ReductionPath (ProjectedStep (scope := scope) (decls := decls) core)

theorem ProjectedStep.decreases {core : RootRelation} (decreases : RootLexDecreasing core)
    {first next : CanonicalAnnotations scope decls} (move : ProjectedStep core first next) :
    Prod.Lex Nat.lt Nat.lt next.val.lexRank first.val.lexRank := by
  cases move with
  | checked term =>
    change Prod.Lex Nat.lt Nat.lt (normalizeAnnotations _).lexRank (normalizeAnnotations _).lexRank
    rw [normalizeAnnotations_lexRank, normalizeAnnotations_lexRank]
    exact (term.decreasesLex decreases).toProdLex

theorem projected_stronglyNormalizing {core : RootRelation} (decreases : RootLexDecreasing core) :
    WellFounded (fun next first : CanonicalAnnotations scope decls => ProjectedStep core first next) :=
  Subrelation.wf (fun move => move.decreases decreases)
    (InvImage.wf (fun written : CanonicalAnnotations scope decls => written.val.lexRank) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

theorem ContextStep.projectMixed {core : RootRelation} {first next : CutSource scope decls}
    (move : ContextStep (mixedSourceRules core) first next) :
    ProjectedSteps core (annotationProjection first) (annotationProjection next) := by
  rcases move.splitMixedSource with term | annotation
  · exact .single (.checked term)
  · have same := annotationProjection_eq_iff.mpr (.single (.inl annotation))
    rw [same]
    exact .refl _

theorem ContextSteps.projectMixed {core : RootRelation} {first next : CutSource scope decls}
    (steps : ContextSteps (mixedSourceRules core) first next) :
    ProjectedSteps core (annotationProjection first) (annotationProjection next) :=
  steps.lift annotationProjection ContextStep.projectMixed

private theorem ProjectedSteps.toConversion {core : RootRelation} {first next : CanonicalAnnotations scope decls}
    (path : ProjectedSteps core first next) : ProjectedConversion core first next :=
  path.lift id (fun edge => .single (.inl edge))

private theorem ProjectedConversion.reverse {core : RootRelation} {first next : CanonicalAnnotations scope decls}
    (path : ProjectedConversion core first next) : ProjectedConversion core next first := by
  induction path with
  | refl term => exact .refl term
  | more step _ ih => exact ih.trans (.single (step.elim Or.inr Or.inl))

private theorem mixed_annotation_projection (core : RootRelation) (term : CutSource scope decls) :
    SourceConversion (mixedSourceRules core) term (annotationProjection term).val := by
  let initial : SourceConversion annotationRules term term.normalizeAnnotations :=
    (normalizeAnnotations_reaches term).lift id (fun move => .single (.inl move))
  exact initial.convert_via_roots (targetRule := mixedSourceRules core) (fun move => .single (.inl (.root (.inr move))))

theorem ProjectedStep.liftConversion {core : RootRelation} {first next : CanonicalAnnotations scope decls}
    (move : ProjectedStep core first next) : SourceConversion (mixedSourceRules core) first.val next.val := by
  cases move with
  | @checked p q term =>
    have inserted : SourceConversion (mixedSourceRules core) p q :=
      ContextStep.convert_via_roots (targetRule := mixedSourceRules core) (fun atRoot => .single (.inl (.root (.inl atRoot)))) term
    exact (mixed_annotation_projection core p).reverse.trans (inserted.trans (mixed_annotation_projection core q))

/-- Erasing the annotation steps and projecting the actual principal
steps gives exactly the mixed source equality. A projected proof
replays as finite actual steps and explicit annotation certificates. -/
theorem mixedConversion_iff_projected {core : RootRelation} {first next : CutSource scope decls} :
    SourceConversion (mixedSourceRules core) first next ↔
      ProjectedConversion core (annotationProjection first) (annotationProjection next) := by
  constructor
  · intro path
    exact path.lift annotationProjection (fun move =>
      move.elim (fun edge => ProjectedSteps.toConversion edge.projectMixed)
        (fun reverse => (ProjectedSteps.toConversion reverse.projectMixed).reverse))
  · intro projected
    have restored := projected.lift (fun node => node.val) (fun move =>
      move.elim ProjectedStep.liftConversion (fun reverse => (reverse.liftConversion).reverse))
    exact (mixed_annotation_projection core first).trans (restored.trans (mixed_annotation_projection core next).reverse)

/-- The remaining condition for a directed lift is a genuine
commutation property. Each checked core step must be reproducible
after normalizing the annotations on both sides. -/
def CoreAnnotationSimulation (core : RootRelation) : Prop :=
  ∀ {localContext : Presheaf.{0}} {localCount : Nat} {localScope : Telescope localContext localCount}
    {localDecls : VariableDeclarations localScope} {first next : CutSource localScope localDecls},
    ContextStep core first next →
      ContextSteps (mixedSourceRules core) first.normalizeAnnotations next.normalizeAnnotations

theorem ProjectedStep.liftDirected {core : RootRelation} (simulate : CoreAnnotationSimulation core)
    {first next : CanonicalAnnotations scope decls} (move : ProjectedStep core first next) :
    ContextSteps (mixedSourceRules core) first.val next.val := by
  cases move with
  | checked principal => exact simulate principal

theorem ContextStep.weakenRoots {firstRule nextRule : RootRelation}
    (includeRoot : ∀ {localContext : Presheaf.{0}} {localCount : Nat} {localScope : Telescope localContext localCount}
      {localDecls : VariableDeclarations localScope} {first next : CutSource localScope localDecls},
      firstRule.moves first next → nextRule.moves first next)
    {first next : CutSource scope decls} (move : ContextStep firstRule first next) : ContextStep nextRule first next := by
  induction move with
  | root move => exact .root (includeRoot move)
  | ascribeBuilt type _ ih => exact .ascribeBuilt type ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuiltCode code ih
  | cut ctx _ ih => exact .cut ctx ih
  | lambda head _ ih => exact .lambda head ih
  | applyFn arg _ ih => exact .applyFn arg ih
  | applyArg fn _ ih => exact .applyArg fn ih
  | pairLeft head tail right _ ih => exact .pairLeft head tail right ih
  | pairRight head tail left _ ih => exact .pairRight head tail left ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathLower family upper body _ ih => exact .pathLower family upper body ih
  | pathUpper family lower body _ ih => exact .pathUpper family lower body ih
  | pathBody family lower upper _ ih => exact .pathBody family lower upper ih
  | pathApply position _ ih => exact .pathApply position ih
  | glueBase formed part _ ih => exact .glueBase formed part ih
  | gluePart formed base _ ih => exact .gluePart formed base ih
  | unglue _ ih => exact .unglue ih
  | composeCap family guards walls _ ih => exact .composeCap family guards walls ih
  | composeWall family cap guards index _ others ih => exact .composeWall family cap guards index ih others

theorem annotationProjection_at_canonical (written : CanonicalAnnotations scope decls) :
    annotationProjection written.val = written := Subtype.ext (written.property)

theorem mixedDirected_iff_projected {core : RootRelation} (simulate : CoreAnnotationSimulation core)
    (first : CutSource scope decls) (next : CanonicalAnnotations scope decls) :
    ContextSteps (mixedSourceRules core) first next.val ↔ ProjectedSteps core (annotationProjection first) next := by
  constructor
  · intro forward
    have mapped := ContextSteps.projectMixed forward
    rw [annotationProjection_at_canonical] at mapped
    exact mapped
  · intro projected
    have initial : ContextSteps (mixedSourceRules core) first (annotationProjection first).val :=
      (normalizeAnnotations_reaches first).lift id (fun move =>
        .single (move.weakenRoots (nextRule := mixedSourceRules core) Or.inr))
    exact initial.trans (projected.lift Subtype.val (ProjectedStep.liftDirected simulate))

theorem mixedJoin_iff_projected {core : RootRelation} (simulate : CoreAnnotationSimulation core)
    (first next : CutSource scope decls) :
    ReductionJoin (ContextStep (mixedSourceRules core)) first next ↔
      ReductionJoin (ProjectedStep core) (annotationProjection first) (annotationProjection next) := by
  constructor
  · rintro ⟨common, left, right⟩
    exact ⟨annotationProjection common, ContextSteps.projectMixed left, ContextSteps.projectMixed right⟩
  · rintro ⟨common, left, right⟩
    exact ⟨common.val, (mixedDirected_iff_projected simulate first common).mpr left,
      (mixedDirected_iff_projected simulate next common).mpr right⟩

theorem mixedSource_sound {core : RootRelation} {host : Host}
    (principalSound : RootSound core host) (annotationSound : RootSound annotationRules host) :
    RootSound (mixedSourceRules core) host := fun move => move.elim principalSound annotationSound

theorem projectedConversion_readback {core : RootRelation} {host : Host}
    (principalSound : RootSound core host) (annotationSound : RootSound annotationRules host)
    {first next : CutSource scope decls}
    (path : ProjectedConversion core (annotationProjection first) (annotationProjection next)) :
    observe host first = observe host next :=
  ((mixedConversion_iff_projected.mpr path).toEquality (mixedSource_sound principalSound annotationSound)).observe_eq

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
