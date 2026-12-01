import CubicalLexicalDirectIdentityAscriptionPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

/-- A finite zig-zag of actual contextual source rules. Equality of
compiler readings is a consequence of the certificate, never a step
of this relation. -/
abbrev SourceConversion (rule : RootRelation) (first next : CutSource scope decls) : Prop :=
  ReductionPath (fun left right => ContextStep rule left right ∨ ContextStep rule right left) first next

theorem SourceConversion.reverse {rule : RootRelation} {first next : CutSource scope decls}
    (path : SourceConversion rule first next) : SourceConversion rule next first := by
  induction path with
  | refl term => exact .refl term
  | more edge _ rest =>
    exact rest.trans (.single (edge.elim Or.inr Or.inl))

theorem SourceConversion.toEquality {rule : RootRelation} {host : Host} {first next : CutSource scope decls}
    (path : SourceConversion rule first next) (sound : RootSound rule host) :
    ContextualEquality host first next := by
  induction path with
  | refl term => exact .refl term
  | more edge _ rest =>
    exact .trans (edge.elim (fun step => step.toEquality sound) (fun step => (step.toEquality sound).symm)) rest

theorem SourceConversion.map {rule targetRule : RootRelation} {target : Presheaf.{0}}
    {targetScope : Telescope target targetCount} {targetDecls : VariableDeclarations targetScope}
    (plug : CutSource scope decls → CutSource targetScope targetDecls)
    (respects : ∀ {before after}, ContextStep rule before after → ContextStep targetRule (plug before) (plug after))
    {first next : CutSource scope decls} (path : SourceConversion rule first next) :
    SourceConversion targetRule (plug first) (plug next) :=
  path.lift plug (fun edge => .single (edge.imp respects respects))

section ReplayRoots

variable {rule targetRule : RootRelation}
variable (replay : ∀ {base : Presheaf.{0}} {n : Nat} {localScope : Telescope base n}
    {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
    rule.moves before after → SourceConversion targetRule before after)

include replay

/-- Replaying root moves by finite conversion certificates suffices
for the whole compatible closure, even at an ordered wall. -/
theorem ContextStep.convert_via_roots {first next : CutSource scope decls}
    (edge : ContextStep rule first next) : SourceConversion targetRule first next := by
  induction edge with
  | root move => exact replay move
  | ascribeBuilt type _ ih => exact SourceConversion.map _ (ContextStep.ascribeBuilt type) ih
  | ascribeBuiltCode type _ ih => exact SourceConversion.map _ (ContextStep.ascribeBuiltCode type) ih
  | cut ctx _ ih => exact SourceConversion.map _ (ContextStep.cut ctx) ih
  | lambda head _ ih => exact SourceConversion.map _ (ContextStep.lambda head) ih
  | applyFn arg _ ih => exact SourceConversion.map _ (ContextStep.applyFn arg) ih
  | applyArg fn _ ih => exact SourceConversion.map _ (ContextStep.applyArg fn) ih
  | pairLeft head tail right _ ih => exact SourceConversion.map _ (ContextStep.pairLeft head tail right) ih
  | pairRight head tail left _ ih => exact SourceConversion.map _ (ContextStep.pairRight head tail left) ih
  | first _ ih => exact SourceConversion.map _ ContextStep.first ih
  | second _ ih => exact SourceConversion.map _ ContextStep.second ih
  | pathAbstract _ ih => exact SourceConversion.map _ ContextStep.pathAbstract ih
  | pathLower family upper body _ ih => exact SourceConversion.map _ (ContextStep.pathLower family upper body) ih
  | pathUpper family lower body _ ih => exact SourceConversion.map _ (ContextStep.pathUpper family lower body) ih
  | pathBody family lower upper _ ih => exact SourceConversion.map _ (ContextStep.pathBody family lower upper) ih
  | pathApply position _ ih => exact SourceConversion.map _ (ContextStep.pathApply position) ih
  | glueBase formed part _ ih => exact SourceConversion.map _ (ContextStep.glueBase formed part) ih
  | gluePart formed base _ ih => exact SourceConversion.map _ (ContextStep.gluePart formed base) ih
  | unglue _ ih => exact SourceConversion.map _ ContextStep.unglue ih
  | composeCap family guards walls _ ih => exact SourceConversion.map _ (ContextStep.composeCap family guards walls) ih
  | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
    let plug (wall : WallSource guards index) := CutSource.compose family cap guards (replaceWall guards before index wall)
    have compatible : ∀ {first next}, ContextStep targetRule first next → ContextStep targetRule (plug first) (plug next) := by
      intro first next child
      apply ContextStep.composeWall family cap guards index
      · simpa [replaceWall] using child
      · intro row different
        simp only [replaceWall, dite_eq_right different]
    have leftTable := eq_replaceWall_of_others guards before before index (fun _ _ => rfl)
    have rightTable := eq_replaceWall_of_others guards before after index others
    have left := congrArg (CutSource.compose family cap guards) leftTable
    have right := congrArg (CutSource.compose family cap guards) rightTable
    have changed := SourceConversion.map plug compatible ih
    change SourceConversion targetRule (.compose family cap guards _) (.compose family cap guards _) at changed
    rw [← left, ← right] at changed
    exact changed

theorem SourceConversion.convert_via_roots {first next : CutSource scope decls}
    (path : SourceConversion rule first next) : SourceConversion targetRule first next :=
  path.lift id (fun edge => edge.elim (ContextStep.convert_via_roots replay)
    (fun back => (ContextStep.convert_via_roots replay back).reverse))

end ReplayRoots

def conversionSetoid (rule : RootRelation) (scope : Telescope context count) (decls : VariableDeclarations scope) :
    Setoid (CutSource scope decls) where
  r := SourceConversion rule
  iseqv := ⟨ReductionPath.refl, SourceConversion.reverse, ReductionPath.trans⟩

/-- Only representatives of equal size in the same certified
source conversion class are identified. -/
def rankedConversionSetoid (rule : RootRelation) (scope : Telescope context count)
    (decls : VariableDeclarations scope) : Setoid (CutSource scope decls) where
  r first next := first.reductionWeight = next.reductionWeight ∧ SourceConversion rule first next
  iseqv :=
    ⟨fun term => ⟨rfl, .refl term⟩, fun same => ⟨same.1.symm, same.2.reverse⟩,
      fun first next => ⟨first.1.trans next.1, first.2.trans next.2⟩⟩

abbrev RankedConversion (rule : RootRelation) (scope : Telescope context count) (decls : VariableDeclarations scope) :=
  Quotient (rankedConversionSetoid rule scope decls)

namespace RankedConversion

variable {rule : RootRelation}

def ofSource (rule : RootRelation) (term : CutSource scope decls) : RankedConversion rule scope decls :=
  Quotient.mk _ term

def weight (term : RankedConversion rule scope decls) : Nat :=
  Quotient.lift (s := rankedConversionSetoid rule scope decls) reductionWeight (fun _ _ same => same.1) term

def forget (term : RankedConversion rule scope decls) : Quotient (conversionSetoid rule scope decls) :=
  Quotient.lift (s := rankedConversionSetoid rule scope decls) (Quotient.mk (conversionSetoid rule scope decls))
    (fun _ _ same => Quotient.sound (s := conversionSetoid rule scope decls) same.2) term

theorem ofSource_eq_iff (first next : CutSource scope decls) :
    ofSource rule first = ofSource rule next ↔
      first.reductionWeight = next.reductionWeight ∧ SourceConversion rule first next :=
  ⟨Quotient.exact (s := rankedConversionSetoid rule scope decls),
    Quotient.sound (s := rankedConversionSetoid rule scope decls)⟩

/-- A step decreases size within one certified class. The projected
class equality must come from a finite zig-zag of the original rules. -/
def Step (first next : RankedConversion rule scope decls) : Prop :=
  next.weight < first.weight ∧ first.forget = next.forget

theorem step_iff_certificate (first next : CutSource scope decls) :
    Step (ofSource rule first) (ofSource rule next) ↔
      next.reductionWeight < first.reductionWeight ∧ SourceConversion rule first next := by
  exact and_congr_right fun _ => ⟨Quotient.exact (s := conversionSetoid rule scope decls),
    Quotient.sound (s := conversionSetoid rule scope decls)⟩

abbrev Steps : RankedConversion rule scope decls → RankedConversion rule scope decls → Prop :=
  ReductionPath Step

def Terminal (term : RankedConversion rule scope decls) : Prop :=
  ∀ next, ¬ Step term next

theorem stronglyNormalizing :
    WellFounded (fun next first : RankedConversion rule scope decls => Step first next) :=
  Subrelation.wf (fun step => step.1) (measure weight).wf

theorem Steps.forget_eq {first next : RankedConversion rule scope decls} (steps : Steps first next) :
    first.forget = next.forget := by
  induction steps with
  | refl => rfl
  | more edge _ rest => exact edge.2.trans rest

theorem forget_eq_ofSource {first next : CutSource scope decls}
    (same : (ofSource rule first).forget = (ofSource rule next).forget) :
    SourceConversion rule first next := Quotient.exact (s := conversionSetoid rule scope decls) same

private theorem eq_of_weight_forget {first next : RankedConversion rule scope decls}
    (weights : first.weight = next.weight) (converts : first.forget = next.forget) : first = next := by
  refine Quotient.inductionOn₂ (motive := fun left right : RankedConversion rule scope decls =>
    left.weight = right.weight → left.forget = right.forget → left = right) first next ?_ weights converts
  intro left right sameWeight sameClass
  exact Quotient.sound (s := rankedConversionSetoid rule scope decls)
    ⟨sameWeight, Quotient.exact (s := conversionSetoid rule scope decls) sameClass⟩

/-- Every certified fork joins by comparing the two weights.
If the weights tie, its targets are already the same ranked class. -/
theorem join_of_forget {first next : RankedConversion rule scope decls}
    (converts : first.forget = next.forget) : ReductionJoin Step first next := by
  rcases Nat.lt_trichotomy first.weight next.weight with less | equal | more
  · exact ⟨first, .refl first, .single ⟨less, converts.symm⟩⟩
  · cases eq_of_weight_forget equal converts
    exact .refl Step first
  · exact ⟨next, .single ⟨more, converts⟩, .refl next⟩

theorem confluent {source first next : RankedConversion rule scope decls}
    (left : Steps source first) (right : Steps source next) : ReductionJoin Step first next :=
  join_of_forget (left.forget_eq.symm.trans right.forget_eq)

/-- The ranked join reflects a finite conversion in the actual
contextual rules, and every such conversion has a ranked join. -/
theorem join_iff_sourceConversion (first next : CutSource scope decls) :
    ReductionJoin Step (ofSource rule first) (ofSource rule next) ↔ SourceConversion rule first next := by
  constructor
  · rintro ⟨_, left, right⟩
    exact forget_eq_ofSource ((Steps.forget_eq left).trans (Steps.forget_eq right).symm)
  · intro path
    exact join_of_forget (Quotient.sound (s := conversionSetoid rule scope decls) path)

theorem normal_form_exists (term : RankedConversion rule scope decls) :
    ∃ normal, Steps term normal ∧ Terminal normal := by
  classical
  apply stronglyNormalizing.induction term
  intro current previous
  by_cases available : ∃ next, Step current next
  · obtain ⟨next, move⟩ := available
    obtain ⟨output, path, terminal⟩ := previous next move
    exact ⟨output, .more move path, terminal⟩
  · exact ⟨current, .refl current, fun next move => available ⟨next, move⟩⟩

/-- A normal form is an abstract least-size class. Choice selects it
from the well-founded existence proof. -/
noncomputable def normalForm (term : RankedConversion rule scope decls) : RankedConversion rule scope decls :=
  Classical.choose (normal_form_exists term)

theorem normalForm_path (term : RankedConversion rule scope decls) : Steps term term.normalForm :=
  (Classical.choose_spec (normal_form_exists term)).1

theorem normalForm_terminal (term : RankedConversion rule scope decls) : Terminal term.normalForm :=
  (Classical.choose_spec (normal_form_exists term)).2

theorem terminal_ofSource_iff (term : CutSource scope decls) :
    Terminal (ofSource rule term) ↔
      ∀ candidate, SourceConversion rule term candidate → term.reductionWeight ≤ candidate.reductionWeight := by
  constructor
  · intro terminal candidate converts
    exact Nat.le_of_not_gt (fun less =>
      terminal (ofSource rule candidate) ((step_iff_certificate term candidate).mpr ⟨less, converts⟩))
  · intro minimal next
    refine Quotient.inductionOn (motive := fun current => ¬ Step (ofSource rule term) current) next ?_
    intro candidate edge
    obtain ⟨less, converts⟩ := (step_iff_certificate term candidate).mp edge
    exact Nat.not_lt_of_ge (minimal candidate converts) less

theorem normalForms_eq_iff_sourceConversion (first next : CutSource scope decls) :
    (ofSource rule first).normalForm = (ofSource rule next).normalForm ↔ SourceConversion rule first next := by
  let left := ofSource rule first
  let right := ofSource rule next
  constructor
  · intro normals
    apply forget_eq_ofSource
    exact (normalForm_path left).forget_eq.trans
      ((congrArg forget normals).trans (normalForm_path right).forget_eq.symm)
  · intro same
    have classEq : left.normalForm.forget = right.normalForm.forget :=
      (normalForm_path left).forget_eq.symm.trans
        ((Quotient.sound (s := conversionSetoid rule scope decls) same).trans (normalForm_path right).forget_eq)
    obtain ⟨_, toLeft, toRight⟩ := join_of_forget classEq
    exact (ReductionPath.eq_of_normal (normalForm_terminal left) toLeft).trans
      (ReductionPath.eq_of_normal (normalForm_terminal right) toRight).symm

theorem original_step (first next : CutSource scope decls)
    (edge : ContextStep rule first next) (weights : next.reductionWeight ≤ first.reductionWeight) :
    Steps (ofSource rule first) (ofSource rule next) := by
  have conversion : SourceConversion rule first next := .single (.inl edge)
  rcases Nat.lt_or_eq_of_le weights with less | equal
  · exact .single ((step_iff_certificate first next).mpr ⟨less, conversion⟩)
  · rw [(ofSource_eq_iff first next).mpr ⟨equal.symm, conversion⟩]
    exact .refl _

section Context

variable {targetRule : RootRelation} {target : Presheaf.{0}}
variable {targetScope : Telescope target targetCount} {targetDecls : VariableDeclarations targetScope}
variable (plug : CutSource scope decls → CutSource targetScope targetDecls)
variable (respects : ∀ {before after}, ContextStep rule before after → ContextStep targetRule (plug before) (plug after))
variable (keepsWeights : ∀ {before after}, before.reductionWeight = after.reductionWeight →
    (plug before).reductionWeight = (plug after).reductionWeight)

/-- A compatible frame descends to the ranked quotient when it
retains equal sizes. The terms in the hole may have another scope. -/
def mapContext (term : RankedConversion rule scope decls) : RankedConversion targetRule targetScope targetDecls :=
  Quotient.lift (s := rankedConversionSetoid rule scope decls) (fun written => ofSource targetRule (plug written))
    (fun first next same =>
      (ofSource_eq_iff (plug first) (plug next)).mpr ⟨keepsWeights same.1, SourceConversion.map plug respects same.2⟩) term

theorem mapContext_step
    (strict : ∀ {before after}, after.reductionWeight < before.reductionWeight →
      (plug after).reductionWeight < (plug before).reductionWeight)
    {first next : RankedConversion rule scope decls} (step : Step first next) :
    Step (mapContext plug respects keepsWeights first) (mapContext plug respects keepsWeights next) := by
  refine Quotient.inductionOn₂ (motive := fun before after => Step before after →
    Step (mapContext plug respects keepsWeights before) (mapContext plug respects keepsWeights after))
    first next ?_ step
  intro before after edge
  obtain ⟨less, converts⟩ := (step_iff_certificate before after).mp edge
  exact (step_iff_certificate (plug before) (plug after)).mpr
      ⟨strict less, SourceConversion.map plug respects converts⟩

end Context

section Kan

variable {arity : Nat} (family : Expr .formation count (scope.dimensionCount + 1)) (cap : CutSource scope decls)
variable (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i) (index : Fin arity)

private def wallContext (term : WallSource (decls := decls) guards index) : CutSource scope decls :=
  .compose family cap guards (replaceWall guards walls index term)

private theorem wallContext_compatible {before after : WallSource (decls := decls) guards index}
    (step : ContextStep rule before after) :
    ContextStep rule (wallContext family cap guards walls index before) (wallContext family cap guards walls index after) := by
  apply ContextStep.composeWall family cap guards index
  · simpa [replaceWall] using step
  · intro i different
    simp only [replaceWall, dite_eq_right different]

private theorem wallContext_equalWeight {before after : WallSource (decls := decls) guards index}
    (weights : before.reductionWeight = after.reductionWeight) :
    (wallContext family cap guards walls index before).reductionWeight =
    (wallContext family cap guards walls index after).reductionWeight := by
  have pointwise : (fun i => (replaceWall guards walls index before i).reductionWeight) =
      fun i => (replaceWall guards walls index after i).reductionWeight := by
    funext i
    by_cases same : i = index
    · subst i
      simpa [replaceWall] using weights
    · simp only [replaceWall, dite_eq_right same]
  simp only [wallContext, reductionWeight, pointwise]

/-- The ranked quotient accepts an actual whole-wall hole with all
other ordered operands and their dependent scopes fixed. -/
def mapKanWall (ranked : RankedConversion rule (.dimension (.face scope (guards index).interpret.face))
    (decls.faceExtension (guards index).interpret.face).dimensionExtension) : RankedConversion rule scope decls :=
  mapContext (wallContext family cap guards walls index) (wallContext_compatible family cap guards walls index)
    (wallContext_equalWeight family cap guards walls index) ranked

theorem mapKanWall_step {first next : RankedConversion rule (.dimension (.face scope (guards index).interpret.face))
    (decls.faceExtension (guards index).interpret.face).dimensionExtension} (move : Step first next) :
    Step (mapKanWall family cap guards walls index first) (mapKanWall family cap guards walls index next) := by
  apply mapContext_step _ _ _ _ move
  intro before after less
  have selected : (replaceWall guards walls index after index).reductionWeight <
      (replaceWall guards walls index before index).reductionWeight := by
    simpa [replaceWall] using less
  have rest (i : Fin arity) (different : i ≠ index) :
      (replaceWall guards walls index before i).reductionWeight =
        (replaceWall guards walls index after i).reductionWeight := by
    simp only [replaceWall, dite_eq_right different]
  have reduced := wallWeight_lt_at index selected rest
  simp only [wallContext, reductionWeight]
  omega

end Kan

theorem normalize_acceptance {host : Host} (sound : RootSound rule host)
    (first : CutSource scope decls) {initial : ParameterSurface scope} (accepted : compile host first = some initial) :
    ∃ (representative : CutSource scope decls) (result : ParameterSurface scope),
      ofSource rule representative = (ofSource rule first).normalForm ∧
      SourceConversion rule first representative ∧ compile host representative = some result ∧
      result.CutFreeSyntax ∧ ∀ receiver, initial.infer receiver = result.infer receiver := by
  obtain ⟨representative, identity⟩ := Quotient.exists_rep (ofSource rule first).normalForm
  have spells : ofSource rule representative = (ofSource rule first).normalForm := identity
  have certificate : SourceConversion rule first representative := forget_eq_ofSource
    ((normalForm_path (ofSource rule first)).forget_eq.trans (congrArg forget spells.symm))
  obtain ⟨result, compiled, free, reads⟩ := (certificate.toEquality sound).compile_preserves accepted
  exact ⟨representative, result, spells, certificate, compiled, free, reads⟩

end RankedConversion

private theorem lex_first_of_four {first next : ((Nat × Nat) × Nat) × Nat}
    (move : Prod.Lex (Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt) Nat.lt next first) :
    next.1.1.1 ≤ first.1.1.1 := by
  cases move with
  | right _ _ => exact Nat.le_refl _
  | left _ _ middle =>
    cases middle with
    | right _ _ => exact Nat.le_refl _
    | left _ _ inner =>
      cases inner with
      | right _ _ => exact Nat.le_refl _
      | left _ _ less => exact Nat.le_of_lt less

theorem ContextStep.canonicalSource_weight_nonincreasing {host : Host} {first next : CutSource scope decls}
    (step : ContextStep (canonicalSourceRules host) first next) : next.reductionWeight ≤ first.reductionWeight :=
  lex_first_of_four step.canonicalOrdinaryRank_decreases

theorem ContextSteps.intoRankedConversion {host : Host} {first next : CutSource scope decls}
    (steps : ContextSteps (canonicalSourceRules host) first next) :
    RankedConversion.Steps (RankedConversion.ofSource (canonicalSourceRules host) first)
      (RankedConversion.ofSource (canonicalSourceRules host) next) :=
  steps.lift (RankedConversion.ofSource (canonicalSourceRules host))
    (fun move => RankedConversion.original_step _ _ move move.canonicalSource_weight_nonincreasing)

theorem ContextSteps.intoRankedFusionBridge {host : Host} {first next : CutSource scope decls}
    (steps : ContextSteps (canonicalSourceWithFusionBridge host) first next) :
    RankedConversion.Steps (RankedConversion.ofSource (canonicalSourceWithFusionBridge host) first)
      (RankedConversion.ofSource (canonicalSourceWithFusionBridge host) next) :=
  steps.lift (RankedConversion.ofSource (canonicalSourceWithFusionBridge host))
    (fun move => RankedConversion.original_step _ _ move (lex_first_of_four move.identityFusionRank_decreases))

/-- The extra directed bridge abbreviates a finite old conversion,
including when installed within an arbitrarily nested term. -/
theorem identityFusion_conversion_iff {host : Host} {first next : CutSource scope decls} :
    SourceConversion (canonicalSourceWithFusionBridge host) first next ↔
      SourceConversion (canonicalSourceRules host) first next := by
  constructor
  · intro converted
    apply SourceConversion.convert_via_roots _ converted
    intro _ _ _ _ _ _ edge
    rcases edge with old | repaired
    · exact .single (.inl (.root old))
    · cases repaired with
      | bridge erase fuse =>
        exact .more (.inr (.root (canonicalSource_includesIdentityAscription host erase)))
          (.single (.inl (.root (.inl (.inl (.inl (.inl (.inr fuse))))))))
  · intro converted
    exact SourceConversion.convert_via_roots (targetRule := canonicalSourceWithFusionBridge host)
      (fun observed => .single (.inl (.root (.inl observed)))) converted

/-- In particular, all original principal root pairs have checked
ranked joins, even when the selected whole walls or declared
endpoints differ. -/
theorem PrincipalRoot.ranked_join {host : Host} {source first next : CutSource scope decls}
    (left : PrincipalRoot host source first) (right : PrincipalRoot host source next) :
    ReductionJoin RankedConversion.Step
      (RankedConversion.ofSource (canonicalSourceRules host) first)
      (RankedConversion.ofSource (canonicalSourceRules host) next) :=
  (RankedConversion.join_iff_sourceConversion first next).mpr
    (.more (.inr (.root (canonicalSourceRules_includesPrincipal host left)))
      (.single (.inl (.root (canonicalSourceRules_includesPrincipal host right)))))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
