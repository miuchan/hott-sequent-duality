import CubicalLexicalDirectWrittenEmpty
import CubicalLexicalDirectSourceCutObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin)
open Lexical (SubstitutionContext)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- A seal introduces an actual checked written quotation. The
comparison at its source is the existing typed empty-face equation. -/
inductive WrittenEmptySealRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | quote {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {source : CutSource scope decls}
      {goal : ExpectedType context} {empty : EmptyCubeContext context}
      (presentation : EmptyQuotePresentation host decls goal empty)
      (checked : EmptyFaceRoot host source presentation.quote) :
      WrittenEmptySealRoot host source presentation.quote

def writtenEmptySealRules (host : Host) : RootRelation := ⟨WrittenEmptySealRoot host⟩

theorem WrittenEmptySealRoot.equation {source target : CutSource scope decls}
    (entry : WrittenEmptySealRoot host source target) : EmptyFaceRoot host source target := by
  cases entry with
  | quote _ checked => exact checked

theorem writtenEmptySeal_replay (host : Host) : RootScriptReplay (writtenEmptySealRules host) := by
  intro _ _ _ _ _ _ _ root scripts
  cases root with
  | quote presentation checked =>
    cases checked with
    | equation empty firstAt nextAt same =>
      exact ⟨presentation.quote, .quote presentation (.equation empty (scripts.recheck firstAt) nextAt same), .refl _⟩

private theorem contextualSeal_weight {source target : CutSource scope decls}
    (move : ContextStep (writtenEmptySealRules host) source target) : 3 ≤ target.reductionWeight := by
  induction move with
  | root entry =>
    cases entry
    exact Nat.le_refl 3
  | @composeWall _ _ _ _ _ family cap guards before after index _ _ found =>
    have bound := wallWeight_ge (fun i => (after i).reductionWeight) index
    simp only [reductionWeight]
    omega
  | _ => simp only [reductionWeight] <;> omega

/-- A script class is sealed when a compatible quotation step
exhibits a seal at one actual occurrence. Using the class makes the
guard independent of all scripts in the surrounding written term. -/
def WrittenEmptySealed (host : Host) (term : ScriptClass scope decls) : Prop :=
  ∃ before, QuotientScriptStep (writtenEmptySealRules host) before term

theorem WrittenEmptySealed.weight {term : ScriptClass scope decls}
    (sealed : WrittenEmptySealed host term) : 3 ≤ scriptClassWeight term := by
  obtain ⟨_, first, next, move, rfl, rfl⟩ := sealed
  exact contextualSeal_weight move

private theorem contextualSeal_hasCut {source target : CutSource scope decls}
    (move : ContextStep (writtenEmptySealRules host) source target) : ¬ target.SourceCutFree := by
  induction move with
  | root entry => cases entry; exact id
  | cut _ _ _ => exact id
  | ascribeBuilt _ _ ih | ascribeBuiltCode _ _ ih | lambda _ _ ih
  | first _ ih | second _ ih | pathAbstract _ ih | pathApply _ _ ih | unglue _ ih => exact ih
  | applyFn _ _ ih | pairLeft _ _ _ _ ih | glueBase _ _ _ ih | pathLower _ _ _ _ ih
  | composeCap _ _ _ _ ih => exact fun free => ih free.1
  | applyArg _ _ ih | pairRight _ _ _ _ ih | gluePart _ _ _ ih => exact fun free => ih free.2
  | pathUpper _ _ _ _ ih => exact fun free => ih free.2.1
  | pathBody _ _ _ _ ih => exact fun free => ih free.2.2
  | composeWall _ _ _ index _ _ ih => exact fun free => ih (free.2 index)

private theorem ScriptEquivalent.cutFree_iff {first next : CutSource scope decls}
    (scripts : ScriptEquivalent first next) : first.SourceCutFree ↔ next.SourceCutFree := by
  induction scripts with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | cut _ _ _ _ _ _ => exact Iff.rfl
  | ascribeBuilt _ _ ih | ascribeBuiltCode _ _ ih | lambda _ _ ih | first _ ih | second _ ih
  | pathAbstract _ ih | pathApply _ _ ih | unglue _ ih => exact ih
  | apply _ _ left right | pair _ _ _ _ left right | glue _ _ _ left right => exact and_congr left right
  | pathAt _ _ _ _ lower upper body => exact and_congr lower (and_congr upper body)
  | compose _ _ _ _ cap walls =>
    exact and_congr cap ⟨fun before i => (walls i).mp (before i), fun after i => (walls i).mpr (after i)⟩

/-- Any cut-free surrounding term is unsealed, at every depth and
in every actual wall telescope. Its structural weight is irrelevant. -/
theorem sourceCutFree_unsealed {term : CutSource scope decls} (cutFree : term.SourceCutFree) :
    ¬ WrittenEmptySealed host (scriptClass term) := by
  rintro ⟨_, before, after, actual, _, classEq⟩
  have equivalent := Quotient.exact (s := scriptSetoid scope decls) classEq
  exact contextualSeal_hasCut actual (equivalent.cutFree_iff.mpr cutFree)

/-- Before a seal, all checked written steps are available. A seal
may be installed at any compatible position. Once a seal exists,
old steps still run when they retain a seal. -/
def OrientedWrittenEmptyStep (host : Host) (first next : ScriptClass scope decls) : Prop :=
  (QuotientScriptStep (checkedScriptWithCutRepair host) first next ∧
    (WrittenEmptySealed host first → WrittenEmptySealed host next)) ∨
  (¬ WrittenEmptySealed host first ∧ QuotientScriptStep (writtenEmptySealRules host) first next)

theorem OrientedWrittenEmptyStep.original_if_unsealed {first next : ScriptClass scope decls}
    (move : QuotientScriptStep (checkedScriptWithCutRepair host) first next)
    (unsealed : ¬ WrittenEmptySealed host first) : OrientedWrittenEmptyStep host first next :=
  .inl ⟨move, fun old => (unsealed old).elim⟩

/-- Every oriented step is already a step of the old checked written
equational extension. The new ordering adds no equation. -/
theorem OrientedWrittenEmptyStep.into_equations {first next : ScriptClass scope decls}
    (move : OrientedWrittenEmptyStep host first next) :
    QuotientScriptStep (checkedScriptWithWrittenEmpty host) first next := by
  rcases move with ⟨old, _⟩ | ⟨_, entry⟩
  · exact QuotientScriptStep.weakenRoots (fun kept => Or.inl kept) old
  · exact QuotientScriptStep.weakenRoots (fun root => Or.inr (WrittenEmptySealRoot.equation root)) entry

theorem OrientedWrittenEmptyStep.reading_eq {first next : ScriptClass scope decls}
    (step : OrientedWrittenEmptyStep host first next) (receiver : Conversions) :
    (compileScriptClass host first).bind (ParameterSurface.infer receiver) =
      (compileScriptClass host next).bind (ParameterSurface.infer receiver) :=
  step.into_equations.reading_eq (checkedScriptWithWrittenEmpty_sound host) receiver

theorem orientedWrittenEmpty_conversion_into_equations {first next : ScriptClass scope decls}
    (zigzag : SimpleFunctions.ReductionPath (fun a b => OrientedWrittenEmptyStep host a b ∨ OrientedWrittenEmptyStep host b a)
      first next) :
    ScriptClassConversion (checkedScriptWithWrittenEmpty host) first next :=
  zigzag.lift id (fun step => .single (step.imp OrientedWrittenEmptyStep.into_equations OrientedWrittenEmptyStep.into_equations))

private noncomputable def sealPhase (host : Host) (term : ScriptClass scope decls) : Nat := by
  classical
  exact if WrittenEmptySealed host term then 0 else 1

theorem orientedWrittenEmpty_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => OrientedWrittenEmptyStep host first next) := by
  let checkedOrder : WellFoundedRelation (ScriptClass scope decls) :=
    ⟨fun next first => QuotientScriptStep (checkedScriptWithCutRepair host) first next,
      checkedScriptWithCutRepair_stronglyNormalizing host⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun term => (sealPhase host term, term))
    (Prod.lex Nat.lt_wfRel checkedOrder).wf)
  intro next first move
  change Prod.Lex Nat.lt checkedOrder.rel (sealPhase host next, next) (sealPhase host first, first)
  classical
  rcases move with ⟨old, keeps⟩ | ⟨fresh, insert⟩
  · by_cases sealedFirst : WrittenEmptySealed host first
    · have sealedNext := keeps sealedFirst
      simp only [sealPhase, ite_eq_left sealedFirst, ite_eq_left sealedNext]
      exact .right _ old
    · by_cases sealedNext : WrittenEmptySealed host next
      · simp only [sealPhase, ite_eq_left sealedNext, ite_eq_right sealedFirst]
        exact .left _ _ (Nat.zero_lt_succ 0)
      · simp only [sealPhase, ite_eq_right sealedFirst, ite_eq_right sealedNext]
        exact .right _ old
  · have sealedNext : WrittenEmptySealed host next := ⟨first, insert⟩
    simp only [sealPhase, ite_eq_left sealedNext, ite_eq_right fresh]
    exact .left _ _ (Nat.zero_lt_succ 0)

/-- The quotient step replays at any supplied actual written
representative. The sealing guard and checked evidence survive the
change of scripts in every compatible position. -/
theorem orientedWrittenEmpty_atRepresentative
    (first : CutSource scope decls) (next : ScriptClass scope decls)
    (move : OrientedWrittenEmptyStep host (scriptClass first) next) :
    ∃ target : CutSource scope decls, scriptClass target = next ∧
      ((ContextStep (checkedScriptWithCutRepair host) first target ∧
        (WrittenEmptySealed host (scriptClass first) → WrittenEmptySealed host (scriptClass target))) ∨
       (¬ WrittenEmptySealed host (scriptClass first) ∧ ContextStep (writtenEmptySealRules host) first target)) := by
  rcases move with ⟨ordinary, keeps⟩ | ⟨unsealed, entry⟩
  · obtain ⟨target, written, ends⟩ :=
      (QuotientScriptStep.atRepresentative (checkedScriptWithCutRepair_replay host) first next).mp ordinary
    exact ⟨target, ends, .inl ⟨written, fun initial => ends.symm ▸ keeps initial⟩⟩
  · obtain ⟨target, written, ends⟩ :=
      (QuotientScriptStep.atRepresentative (writtenEmptySeal_replay host) first next).mp entry
    exact ⟨target, ends, .inr ⟨unsealed, written⟩⟩

theorem ContextStep.installWrittenEmptySeal {first next : CutSource scope decls}
    (actual : ContextStep (writtenEmptySealRules host) first next)
    (unsealed : ¬ WrittenEmptySealed host (scriptClass first)) :
    OrientedWrittenEmptyStep host (scriptClass first) (scriptClass next) :=
  .inr ⟨unsealed, ⟨first, next, actual, rfl, rfl⟩⟩

/-- A seal can be inserted under a genuine mixed cut using the
original typed declarations, provided no earlier seal is present
in the enclosing written term. -/
theorem ContextStep.installWrittenEmptySeal_underCut (ctx : SubstitutionContext)
    {first next : CutSource ctx.source ctx.sourceDecls}
    (actual : ContextStep (writtenEmptySealRules host) first next)
    (unsealed : ¬ WrittenEmptySealed host (scriptClass (.cut ctx first))) :
    OrientedWrittenEmptyStep host (scriptClass (.cut ctx first)) (scriptClass (.cut ctx next)) :=
  (ContextStep.cut ctx actual).installWrittenEmptySeal unsealed

/-- Insert a quotation at one ordered Kan wall. Other walls retain
their own typed scopes and literal source terms. -/
theorem ContextStep.installWrittenEmptySeal_atWall {arity : Nat}
    (family : Expr .formation count (scope.dimensionCount + 1)) (cap : CutSource scope decls)
    (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i)
    (index : Fin arity) {next : WallSource (decls := decls) guards index}
    (actual : ContextStep (writtenEmptySealRules host) (walls index) next)
    (unsealed : ¬ WrittenEmptySealed host (scriptClass (.compose family cap guards walls))) :
    OrientedWrittenEmptyStep host (scriptClass (.compose family cap guards walls))
      (scriptClass (.compose family cap guards (replaceWall guards walls index next))) :=
  (ContextStep.composeAtWall family cap guards walls index actual).installWrittenEmptySeal unsealed

/-- Compatible steps derived from two checked empty-face equations
join at the same written quotation, inside their actual context.
This retains the old empty equality at occurrences with a common
offered quotation that are unsealed on both sides. -/
theorem EmptyQuotePresentation.oriented_context_join {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (presentation : EmptyQuotePresentation host decls goal empty)
    {left right : CutSource scope decls}
    (leftEq : EmptyFaceRoot host left presentation.quote)
    (rightEq : EmptyFaceRoot host right presentation.quote)
    {newContext : Presheaf.{0}} {newCount : Nat} {newScope : Telescope newContext newCount}
    {newDecls : VariableDeclarations newScope}
    (fill : CutSource scope decls → CutSource newScope newDecls)
    (lifts : ∀ {before after}, ContextStep (writtenEmptySealRules host) before after →
      ContextStep (writtenEmptySealRules host) (fill before) (fill after))
    (leftFresh : ¬ WrittenEmptySealed host (scriptClass (fill left)))
    (rightFresh : ¬ WrittenEmptySealed host (scriptClass (fill right))) :
    ReductionJoin (OrientedWrittenEmptyStep host) (scriptClass (fill left)) (scriptClass (fill right)) :=
  ⟨scriptClass (fill presentation.quote),
    .single ((lifts (.root (.quote presentation leftEq))).installWrittenEmptySeal leftFresh),
    .single ((lifts (.root (.quote presentation rightEq))).installWrittenEmptySeal rightFresh)⟩

/-- All cut-free compatible placements of the old equation retain
its join into the common actual quotation. -/
theorem EmptyQuotePresentation.oriented_cutFree_context_join {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (presentation : EmptyQuotePresentation host decls goal empty)
    {left right : CutSource scope decls}
    (leftEq : EmptyFaceRoot host left presentation.quote)
    (rightEq : EmptyFaceRoot host right presentation.quote)
    {newContext : Presheaf.{0}} {newCount : Nat} {newScope : Telescope newContext newCount}
    {newDecls : VariableDeclarations newScope}
    (fill : CutSource scope decls → CutSource newScope newDecls)
    (lifts : ∀ {before after}, ContextStep (writtenEmptySealRules host) before after →
      ContextStep (writtenEmptySealRules host) (fill before) (fill after))
    (leftFree : (fill left).SourceCutFree) (rightFree : (fill right).SourceCutFree) :
    ReductionJoin (OrientedWrittenEmptyStep host) (scriptClass (fill left)) (scriptClass (fill right)) :=
  presentation.oriented_context_join leftEq rightEq fill lifts
    (sourceCutFree_unsealed leftFree) (sourceCutFree_unsealed rightFree)

/-- Short checked opposite-endpoint residuals are necessarily
unsealed. Each installs the same actual written quotation as a
strict directed step. -/
theorem opposite_endpoints_oriented_written_join {source left right : CutSource scope decls}
    (usesRegistry : host.lexical.conversions = PathConfluenceObstruction.registry)
    (first : PrincipalRoot host source left) (next : PrincipalRoot host source right)
    (opposite : OppositeDeclaredEndpointPair source left right)
    (leftShort : left.reductionWeight < 3) (rightShort : right.reductionWeight < 3) :
    ReductionJoin (OrientedWrittenEmptyStep host) (scriptClass left) (scriptClass right) := by
  obtain ⟨_, shared, firstEq, nextEq⟩ := opposite_endpoints_written_quote usesRegistry first next opposite
  exact shared.oriented_context_join firstEq nextEq id (fun step => step)
    (fun marked => Nat.not_le_of_gt leftShort marked.weight)
    (fun marked => Nat.not_le_of_gt rightShort marked.weight)

/-- The checked false-face counterexample now has a directed join at
its genuine written empty quotation, in the terminating relation. -/
theorem actual_false_face_oriented_written_join :
    ∃ (host : Host) (context : Presheaf.{0}) (count : Nat)
      (scope : Telescope context count) (decls : VariableDeclarations scope)
      (source left right : CutSource scope decls),
      PrincipalRoot host source left ∧ PrincipalRoot host source right ∧
      OppositeDeclaredEndpointPair source left right ∧
      ReductionJoin (OrientedWrittenEmptyStep host) (scriptClass left) (scriptClass right) := by
  obtain ⟨lower, upper, _, oldNonjoin⟩ := EmptyPathExample.checked_empty_face_nonjoin
  have opposite := (lower.canonicalSource_sameRoot_cases upper).resolve_left oldNonjoin
  exact ⟨_, _, _, _, _, _, _, _, lower, upper, opposite,
    opposite_endpoints_oriented_written_join rfl lower upper opposite (by decide) (by decide)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
