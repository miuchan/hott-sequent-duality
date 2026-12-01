import CubicalLexicalDirectCanonicalEqualityTransport

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- The compacting direction of an actual typed empty-face equation.
No extra constructors are introduced, and the number of visible
names cannot increase. -/
def emptyCompactionRules (host : Host) : RootRelation :=
  ⟨fun first next => EmptyFaceRoot host first next ∧
    next.visibleNames ≤ first.visibleNames ∧ next.reductionWeight < first.reductionWeight⟩

/-- Require an explicit witness that this compacting edge is already
an equality of the canonical system. -/
def witnessedEmptyCompactionRules (host : Host) : RootRelation :=
  ⟨fun first next => (emptyCompactionRules host).moves first next ∧
    CanonicalWrittenEmptyConversion host (scriptClass first) (scriptClass next)⟩

def withCompaction (host : Host) (added : RootRelation) : RootRelation :=
  ⟨fun first next => (checkedWithNameAliasRules host).moves first next ∨ added.moves first next⟩

abbrev compactCanonicalCheckedEmpty (host : Host) : ScriptClass scope decls → ScriptClass scope decls → Prop :=
  CanonicalMultipleEmptyStepFor (withCompaction host (emptyCompactionRules host)) host

abbrev witnessedCompactCanonicalCheckedEmpty (host : Host) : ScriptClass scope decls → ScriptClass scope decls → Prop :=
  CanonicalMultipleEmptyStepFor (withCompaction host (witnessedEmptyCompactionRules host)) host

theorem emptyCompactionRules_sound (host : Host) : RootSound (emptyCompactionRules host) host := by
  rintro _ _ _ _ _ _ ⟨equation, _, _⟩
  cases equation with
  | equation empty firstAt nextAt same =>
    exact ContextualEquality.empty_face empty firstAt nextAt same

theorem emptyCompactionRules_replay (host : Host) : RootScriptReplay (emptyCompactionRules host) := by
  rintro _ _ _ _ _ _ _ ⟨equation, names, size⟩ scripts
  cases equation with
  | equation empty firstAt nextAt same =>
    exact ⟨_, ⟨.equation empty (scripts.recheck firstAt) nextAt same,
      scripts.visibleNames_eq ▸ names, scripts.weight_eq ▸ size⟩, .refl _⟩

theorem witnessedEmptyCompactionRules_replay (host : Host) :
    RootScriptReplay (witnessedEmptyCompactionRules host) := by
  rintro _ _ _ _ first next representative ⟨compact, witness⟩ scripts
  obtain ⟨target, replayed, reaches⟩ := emptyCompactionRules_replay host compact scripts
  have starts : scriptClass first = scriptClass representative := Quotient.sound scripts
  have ends : scriptClass next = scriptClass target := Quotient.sound reaches
  exact ⟨target, ⟨replayed, starts ▸ ends ▸ witness⟩, reaches⟩

private theorem withCompaction_stronglyNormalizing (host : Host) (added : RootRelation)
    (decreases : RootDecreasing added) :
    WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep (withCompaction host added) first next) := by
  let inherited : WellFoundedRelation (ScriptClass scope decls) :=
    ⟨fun next first => QuotientScriptStep (checkedWithNameAliasRules host) first next,
      checkedWithNameAliasRules_stronglyNormalizing host⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun q => (scriptClassWeight q, q)) (Prod.lex Nat.lt_wfRel inherited).wf)
  rintro _ _ ⟨first, next, written, rfl, rfl⟩
  have cases : ContextStep (checkedWithNameAliasRules host) first next ∨ ContextStep added first next :=
    ContextStep.splitRootUnion written
  rcases cases with old | compact
  · have step : QuotientScriptStep (checkedWithNameAliasRules host) (scriptClass first) (scriptClass next) :=
      ⟨first, next, old, rfl, rfl⟩
    change Prod.Lex Nat.lt inherited.rel (next.reductionWeight, scriptClass next)
      (first.reductionWeight, scriptClass first)
    rcases Nat.lt_or_eq_of_le step.checkedNameAliasWeight_le with smaller | equal
    · exact .left _ _ smaller
    · have same : next.reductionWeight = first.reductionWeight := equal
      rw [same]
      exact .right _ step
  · exact .left _ _ (compact.decreases decreases)

theorem compactCanonicalCheckedEmpty_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => compactCanonicalCheckedEmpty host first next) :=
  canonicalMultipleEmptyFor_stronglyNormalizing host (withCompaction host (emptyCompactionRules host))
    (withCompaction_stronglyNormalizing host _ (fun root => root.2.2))

theorem witnessedCompactCanonicalCheckedEmpty_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => witnessedCompactCanonicalCheckedEmpty host first next) :=
  canonicalMultipleEmptyFor_stronglyNormalizing host (withCompaction host (witnessedEmptyCompactionRules host))
    (withCompaction_stronglyNormalizing host _ (fun root => root.1.2.2))

theorem canonicalStep_into_compact {first next : ScriptClass scope decls}
    (step : canonicalMultipleCheckedEmpty host first next) :
    compactCanonicalCheckedEmpty host first next := by
  rcases step with ⟨old, counters⟩ | quote
  · exact .inl ⟨QuotientScriptStep.weakenRoots Or.inl old, counters⟩
  · exact .inr quote

theorem canonicalStep_into_witnessedCompact {first next : ScriptClass scope decls}
    (step : canonicalMultipleCheckedEmpty host first next) :
    witnessedCompactCanonicalCheckedEmpty host first next := by
  rcases step with ⟨old, counters⟩ | quote
  · exact .inl ⟨QuotientScriptStep.weakenRoots Or.inl old, counters⟩
  · exact .inr quote

theorem ContextStep.emptyCompaction_into_canonical {first next : CutSource scope decls}
    (step : ContextStep (emptyCompactionRules host) first next) :
    compactCanonicalCheckedEmpty host (scriptClass first) (scriptClass next) :=
  .inl ⟨⟨first, next, step.weakenRoots Or.inr, rfl, rfl⟩,
    step.visibleNames_le (rule := emptyCompactionRules host) (fun root => root.2.1),
    Nat.le_of_lt (step.decreases (fun root => root.2.2))⟩

theorem ContextStep.witnessedEmptyCompaction_into_canonical {first next : CutSource scope decls}
    (step : ContextStep (witnessedEmptyCompactionRules host) first next) :
    witnessedCompactCanonicalCheckedEmpty host (scriptClass first) (scriptClass next) :=
  .inl ⟨⟨first, next, step.weakenRoots Or.inr, rfl, rfl⟩,
    step.visibleNames_le (rule := witnessedEmptyCompactionRules host) (fun root => root.1.2.1),
    Nat.le_of_lt (step.decreases (fun root => root.1.2.2))⟩

theorem compactCanonicalCheckedEmpty_into_equations {first next : ScriptClass scope decls}
    (step : compactCanonicalCheckedEmpty host first next) :
    QuotientScriptStep
      (⟨fun before after => (checkedWithNameAliasRules host).moves before after ∨ EmptyFaceRoot host before after⟩ :
        RootRelation) first next := by
  apply QuotientScriptStep.weakenRoots
    (old := ⟨fun before after =>
      (withCompaction host (emptyCompactionRules host)).moves before after ∨ EmptyFaceRoot host before after⟩)
    (move := step.into_equations)
  intro _ _ _ _ _ _ root
  rcases root with (old | compact) | quote
  · exact .inl old
  · exact .inr compact.1
  · exact .inr quote

def canonicalEquationRoots (host : Host) : RootRelation :=
  ⟨fun first next => (checkedWithNameAliasRules host).moves first next ∨ CanonicalEmptyQuoteRoot host first next⟩

private theorem reverseCanonical {first next : ScriptClass scope decls}
    (path : CanonicalWrittenEmptyConversion host first next) :
    CanonicalWrittenEmptyConversion host next first := by
  induction path with
  | refl => exact .refl _
  | more edge _ tail => exact tail.trans (.single edge.symm)

/-- The counter tests constrain scheduling. The canonical calculus
still generates exactly the equations of the original checked roots
and the compatible canonical quote roots. -/
theorem canonicalConversion_iff_equationalRoots {first next : ScriptClass scope decls} :
    CanonicalWrittenEmptyConversion host first next ↔
      ScriptClassConversion (canonicalEquationRoots host) first next := by
  constructor
  · have keep {before after : ScriptClass scope decls} (step : canonicalMultipleCheckedEmpty host before after) :
        QuotientScriptStep (canonicalEquationRoots host) before after := by
      rcases step with ⟨old, _⟩ | quote
      · exact QuotientScriptStep.weakenRoots Or.inl old
      · exact QuotientScriptStep.weakenRoots Or.inr quote
    intro path
    exact path.lift id (fun edge => .single (edge.imp keep keep))
  · have expand {before after : ScriptClass scope decls}
        (step : QuotientScriptStep (canonicalEquationRoots host) before after) :
        CanonicalWrittenEmptyConversion host before after := by
      obtain ⟨source, target, written, rfl, rfl⟩ := step
      have cases : ContextStep (checkedWithNameAliasRules host) source target ∨
          ContextStep (canonicalEmptyQuoteRules host) source target := ContextStep.splitRootUnion written
      rcases cases with old | quote
      · exact checkedConversion_into_canonicalWrittenEmpty (.single (.inl ⟨source, target, old, rfl, rfl⟩))
      · exact .single (.inl (.inr ⟨source, target, quote, rfl, rfl⟩))
    intro path
    exact path.lift id (fun edge => edge.elim expand (fun back => reverseCanonical (expand back)))

private theorem scriptConversion_on_representatives {rule : RootRelation} {first next : CutSource scope decls}
    (path : ScriptClassConversion rule (scriptClass first) (scriptClass next)) :
    SourceConversion (withScriptChanges rule) first next := by
  let eqv := conversionSetoid (withScriptChanges rule) scope decls
  let writtenClass : ScriptClass scope decls → Quotient eqv :=
    Quotient.lift (fun term => Quotient.mk eqv term)
      (fun before after scripts => Quotient.sound (s := eqv)
        (show SourceConversion (withScriptChanges rule) before after from .single (.inl (.root (.inr scripts)))))
  have sameEdge {before after : ScriptClass scope decls} (edge : QuotientScriptStep rule before after) :
      writtenClass before = writtenClass after := by
    obtain ⟨source, target, written, rfl, rfl⟩ := edge
    change Quotient.mk eqv source = Quotient.mk eqv target
    exact Quotient.sound (s := eqv) (show SourceConversion (withScriptChanges rule) source target from
      .single (.inl (written.weakenRoots Or.inl)))
  have samePath {before after : ScriptClass scope decls} (edges : ScriptClassConversion rule before after) :
      writtenClass before = writtenClass after := by
    induction edges with
    | refl => rfl
    | more edge _ tail => exact (edge.elim sameEdge (fun back => (sameEdge back).symm)).trans tail
  exact Quotient.exact (s := eqv) (samePath path)

private def addedEquationRoots (host : Host) (added : RootRelation) : RootRelation :=
  ⟨fun first next => (withCompaction host added).moves first next ∨
    CanonicalEmptyQuoteRoot host first next⟩

private theorem addedEquationRoots_expands {added : RootRelation} {first next : CutSource scope decls}
    (witness : added.moves first next → CanonicalWrittenEmptyConversion host (scriptClass first) (scriptClass next))
    (root : (addedEquationRoots host added).moves first next) :
    SourceConversion (withScriptChanges (canonicalEquationRoots host)) first next := by
  rcases root with (old | compact) | quote
  · exact .single (.inl (.root (.inl (.inl old))))
  · exact scriptConversion_on_representatives (canonicalConversion_iff_equationalRoots.mp (witness compact))
  · exact .single (.inl (.root (.inl (.inr quote))))

abbrev WitnessedCompactConversion (host : Host) (first next : ScriptClass scope decls) : Prop :=
  ReductionPath (fun a b => witnessedCompactCanonicalCheckedEmpty host a b ∨
    witnessedCompactCanonicalCheckedEmpty host b a) first next

/-- Every root carrying an old conversion witness can be adjoined
without changing the canonical equations. The witness replays as a
compatible zigzag under every dependent context and Kan wall. -/
theorem canonicalWithCompaction_conversion_iff (host : Host) (added : RootRelation)
    (witness : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
      {first next : CutSource s ds},
      added.moves first next → CanonicalWrittenEmptyConversion host (scriptClass first) (scriptClass next))
    {first next : ScriptClass scope decls} :
    ReductionPath (fun a b => CanonicalMultipleEmptyStepFor (withCompaction host added) host a b ∨
      CanonicalMultipleEmptyStepFor (withCompaction host added) host b a) first next ↔
      CanonicalWrittenEmptyConversion host first next := by
  constructor
  · have keep {before after : ScriptClass scope decls}
        (step : CanonicalMultipleEmptyStepFor (withCompaction host added) host before after) :
        QuotientScriptStep (addedEquationRoots host added) before after := by
      rcases step with ⟨old, _⟩ | quote
      · exact QuotientScriptStep.weakenRoots Or.inl old
      · exact QuotientScriptStep.weakenRoots Or.inr quote
    intro path
    have expanded : ScriptClassConversion (addedEquationRoots host added) first next :=
      path.lift id (fun edge => .single (edge.imp keep keep))
    have prior := (scriptClassConversion_iff_of_root_expansions
      (old := canonicalEquationRoots host) (extended := addedEquationRoots host added)
      (fun root => root.imp Or.inl id) (fun root => addedEquationRoots_expands witness root) first next).mp expanded
    exact canonicalConversion_iff_equationalRoots.mpr prior
  · intro path
    have embed {before after : ScriptClass scope decls} (step : canonicalMultipleCheckedEmpty host before after) :
        CanonicalMultipleEmptyStepFor (withCompaction host added) host before after := by
      rcases step with ⟨old, counters⟩ | quote
      · exact .inl ⟨QuotientScriptStep.weakenRoots Or.inl old, counters⟩
      · exact .inr quote
    exact path.lift id (fun edge => .single (edge.imp embed embed))

theorem witnessedCompactConversion_iff_canonical {first next : ScriptClass scope decls} :
    WitnessedCompactConversion host first next ↔ CanonicalWrittenEmptyConversion host first next :=
  canonicalWithCompaction_conversion_iff host (witnessedEmptyCompactionRules host) (fun root => root.2)

theorem checkAnnotatedEqualityOnScripts_congr_witnessedCompact
    {written : Expr .formation count scope.dimensionCount} (generators : FiniteGenerators context)
    (tests : AnnotatedEqualityTests (decls := decls) host written generators)
    {first next movedFirst movedNext : ScriptClass scope decls}
    (left : WitnessedCompactConversion host first movedFirst)
    (right : WitnessedCompactConversion host next movedNext) :
    checkAnnotatedEqualityOnScripts host written generators tests first next =
      checkAnnotatedEqualityOnScripts host written generators tests movedFirst movedNext :=
  checkAnnotatedEqualityOnScripts_congr generators tests
    (witnessedCompactConversion_iff_canonical.mp left) (witnessedCompactConversion_iff_canonical.mp right)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
