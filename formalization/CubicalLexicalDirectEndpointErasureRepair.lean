import CubicalLexicalDirectEndpointOperandRepair
import CubicalLexicalDirectScriptAscriptionPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {base rule : RootRelation}

/-- The actual common source of an endpoint repair and a competing
root that removes its beta-side type ascription. Its checked local
equality is kept independently of any global soundness assumption. -/
structure CheckedBetaCutPeak (base : RootRelation) (host : Host)
    (beta endpoint : CutSource scope decls) (changed : CutSource scope.dimension decls.dimensionExtension) where
  fork : CheckedEndpointFork host beta endpoint
  oriented : endpoint.reductionWeight ≤ beta.reductionWeight
  change : base.moves (.ascribeBuilt fork.family fork.line) changed
  checked : ContextualEquality host (.ascribeBuilt fork.family fork.line) changed
  lost : ∀ code body, changed ≠ .ascribeBuilt code body

namespace CheckedBetaCutPeak

variable {beta endpoint : CutSource scope decls} {changed : CutSource scope.dimension decls.dimensionExtension}

def cutResult (peak : CheckedBetaCutPeak base host beta endpoint changed) : CutSource scope decls :=
  .cut (SubstitutionContext.singleDimension decls peak.fork.position) changed

theorem beta_to_cut (peak : CheckedBetaCutPeak base host beta endpoint changed) :
    ContextStep base beta peak.cutResult := by
  have step : ContextStep base
      (.cut (SubstitutionContext.singleDimension decls peak.fork.position) (.ascribeBuilt peak.fork.family peak.fork.line))
      peak.cutResult :=
    .cut _ (.root peak.change)
  exact (congrArg (fun before => ContextStep base before peak.cutResult) peak.fork.betaShape).mpr step

theorem cut_equal (peak : CheckedBetaCutPeak base host beta endpoint changed) :
    ContextualEquality host beta peak.cutResult := by
  have equality : ContextualEquality host
      (.cut (SubstitutionContext.singleDimension decls peak.fork.position) (.ascribeBuilt peak.fork.family peak.fork.line))
      peak.cutResult :=
    .cut _ peak.checked
  exact (congrArg (fun before => ContextualEquality host before peak.cutResult) peak.fork.betaShape).mpr equality

/-- Recheck both actual residuals at the complete original reading. -/
theorem exact (peak : CheckedBetaCutPeak base host beta endpoint changed) :
    Nonempty (PrincipalComputation host peak.cutResult endpoint) := by
  obtain ⟨old⟩ := peak.fork.exact
  obtain ⟨read, checked, same⟩ := peak.cut_equal.transport old.sourceAt
  exact ⟨⟨read, old.after, checked, old.targetAt, same.symm.trans old.reads⟩⟩

/-- Identity deletion is the basic lost-ascription case. The step
still occurs inside the same checked signed cut. -/
def ofIdentity (fork : CheckedEndpointFork host beta endpoint)
    (oriented : endpoint.reductionWeight ≤ beta.reductionWeight)
    (erase : IdentityAscriptionRoot host (.ascribeBuilt fork.family fork.line) fork.line)
    (lost : ∀ code body, fork.line ≠ .ascribeBuilt code body) :
    CheckedBetaCutPeak (scriptComputationRules host) host beta endpoint fork.line := by
  refine ⟨fork, oriented, scriptComputation_includesIdentityAscription host erase, ?_, lost⟩
  obtain ⟨checked⟩ := erase.exact
  exact .principal checked

end CheckedBetaCutPeak

/-- Orient the two actual residuals by their current syntax. At equal
weight the dimension cut precedes the endpoint ascription. -/
inductive EndpointCutShortcut (base : RootRelation) (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | toEndpoint {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {beta endpoint : CutSource scope decls}
      {changed : CutSource scope.dimension decls.dimensionExtension}
      (peak : CheckedBetaCutPeak base host beta endpoint changed)
      (oriented : endpoint.reductionWeight ≤ peak.cutResult.reductionWeight) :
      EndpointCutShortcut base host peak.cutResult endpoint
  | toCut {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {beta endpoint : CutSource scope decls}
      {changed : CutSource scope.dimension decls.dimensionExtension}
      (peak : CheckedBetaCutPeak base host beta endpoint changed)
      (oriented : peak.cutResult.reductionWeight < endpoint.reductionWeight) :
      EndpointCutShortcut base host endpoint peak.cutResult

theorem EndpointCutShortcut.checked {first next : CutSource scope decls}
    (move : EndpointCutShortcut base host first next) : Nonempty (PrincipalComputation host first next) := by
  cases move with
  | toEndpoint peak _ => exact peak.exact
  | toCut peak _ =>
    obtain ⟨checked⟩ := peak.exact
    exact ⟨⟨checked.after, checked.before, checked.targetAt, checked.sourceAt, checked.reads.symm⟩⟩

theorem EndpointCutShortcut.decreases {first next : CutSource scope decls}
    (move : EndpointCutShortcut base host first next) : LexRankLt next first := by
  cases move with
  | toCut _ oriented => exact .inl oriented
  | toEndpoint peak oriented =>
    rcases Nat.lt_or_eq_of_le oriented with strict | tie
    · exact .inl strict
    · obtain ⟨code, body, shape⟩ := peak.fork.endpointShape
      have exactWeights := (congrArg reductionWeight shape).symm.trans tie
      have order := cutAboveAscribe (SubstitutionContext.singleDimension decls peak.fork.position) code
        _ body exactWeights
      exact (congrArg (fun target => LexRankLt target peak.cutResult) shape).mpr order

theorem CheckedBetaCutPeak.join {beta endpoint : CutSource scope decls}
    {changed : CutSource scope.dimension decls.dimensionExtension}
    (peak : CheckedBetaCutPeak base host beta endpoint changed)
    (included : ∀ {source target : CutSource scope decls}, EndpointCutShortcut base host source target → rule.moves source target) :
    ReductionJoin (ContextStep rule) endpoint peak.cutResult := by
  by_cases oriented : endpoint.reductionWeight ≤ peak.cutResult.reductionWeight
  · exact ⟨endpoint, .refl _, .single (.root (included (.toEndpoint peak oriented)))⟩
  · exact ⟨peak.cutResult, .single (.root (included (.toCut peak (Nat.lt_of_not_ge oriented)))), .refl _⟩

/-- Keep the actual checked common peak as a witness while allowing
its source cut to use another spelling of the same geometry. -/
def endpointCutShortcutRules (base : RootRelation) (host : Host) : RootRelation :=
  ⟨fun representative target =>
    ∃ original, EndpointCutShortcut base host original target ∧ ScriptEquivalent original representative⟩

theorem endpointCutShortcut_replay (base : RootRelation) (host : Host) :
    RootScriptReplay (endpointCutShortcutRules base host) := by
  rintro _ _ _ _ _ target _ ⟨source, actual, scripts⟩ same
  exact ⟨target, ⟨source, actual, scripts.trans same⟩, .refl _⟩

theorem endpointCutShortcut_sound (base : RootRelation) (host : Host) :
    RootSound (endpointCutShortcutRules base host) host := by
  rintro _ _ _ _ _ _ ⟨_, actual, scripts⟩
  obtain ⟨checked⟩ := actual.checked
  exact .principal ⟨checked.before, checked.after, scripts.recheck checked.sourceAt, checked.targetAt, checked.reads⟩

theorem endpointCutShortcut_decreases (base : RootRelation) (host : Host) :
    RootLexDecreasing (endpointCutShortcutRules base host) := by
  rintro _ _ _ _ _ _ ⟨_, actual, scripts⟩
  have decreases := actual.decreases
  unfold LexRankLt at decreases ⊢
  simp only [preorderRank] at decreases ⊢
  rwa [scripts.weight_eq, congrArg preorderValue scripts.preorderWord_eq] at decreases

/-- Exactly the lost-shell branch of the old classifier supplies
this certificate. The competing root's local correctness is
derived from the given original rule relation. -/
theorem EndpointRepairRoot.recoverCutPeak {source endpoint current : CutSource scope decls}
    (old : EndpointRepairRoot host source endpoint)
    (residual : EndpointCutResidual base source current) (sound : RootSound base host) :
    ∃ (changed : CutSource scope.dimension decls.dimensionExtension)
      (peak : CheckedBetaCutPeak base host source endpoint changed), current = peak.cutResult := by
  cases old with
  | toEndpoint fork oriented =>
    have below := (congrArg (fun before => EndpointCutResidual base before current) fork.betaShape).mp residual
    obtain ⟨changed, actual, result, lost⟩ := below
    exact ⟨changed, ⟨fork, oriented, actual, sound actual, lost⟩, result⟩
  | toBeta fork _ =>
    obtain ⟨_, _, formed⟩ := fork.endpointShape
    exact ((congrArg (fun before => EndpointCutResidual base before current) formed).mp residual).elim

theorem EndpointRepairRoot.cutResidual_join {source endpoint current : CutSource scope decls}
    (old : EndpointRepairRoot host source endpoint)
    (residual : EndpointCutResidual base source current) (sound : RootSound base host)
    (included : ∀ {first next : CutSource scope decls},
      (endpointCutShortcutRules base host).moves first next → rule.moves first next) :
    ReductionJoin (ContextStep rule) endpoint current := by
  obtain ⟨_, peak, rfl⟩ := old.recoverCutPeak residual sound
  exact peak.join (fun move => included ⟨_, move, .refl _⟩)

/-- Apply the same repair after a competing step was reflected
back to the original checked script representative. -/
theorem EndpointRepairRoot.cutResidual_scriptJoin {source endpoint current representative : CutSource scope decls}
    (old : EndpointRepairRoot host source endpoint)
    (residual : EndpointCutResidual base source current) (sound : RootSound base host)
    (scripts : ScriptEquivalent representative current) (replay : RootScriptReplay rule)
    (included : ∀ {first next : CutSource scope decls},
      (endpointCutShortcutRules base host).moves first next → rule.moves first next) :
    ScriptJoin rule endpoint representative := by
  have joined := (ScriptJoin.ofJoin (old.cutResidual_join residual sound included)).quotient
  have exactClass : scriptClass representative = scriptClass current :=
    Quotient.sound (s := scriptSetoid scope decls) scripts
  exact (ScriptJoin.iff_quotientJoin replay endpoint representative).mpr (exactClass.symm ▸ joined)

private theorem CheckedBetaCutPeak.expand {beta endpoint : CutSource scope decls}
    {changed : CutSource scope.dimension decls.dimensionExtension}
    (peak : CheckedBetaCutPeak base host beta endpoint changed) (old : IncludesEndpointRepair base host) :
    SourceConversion (withScriptChanges base) peak.cutResult endpoint :=
  .more (.inr (peak.beta_to_cut.weakenRoots (nextRule := withScriptChanges base) fun step => .inl step))
    (.single (.inl (.root (.inl (old (.toEndpoint peak.fork peak.oriented))))))

/-- This is a shortcut for the two actual old branches, so it
contributes an old conversion rather than an additional equation. -/
theorem endpointCutShortcut_expand {first next : CutSource scope decls}
    (move : (endpointCutShortcutRules base host).moves first next) (old : IncludesEndpointRepair base host) :
    SourceConversion (withScriptChanges base) first next := by
  obtain ⟨literal, checked, scripts⟩ := move
  refine .more (.inr (.root (.inr scripts))) ?_
  cases checked with
  | toEndpoint peak _ => exact peak.expand old
  | toCut peak _ => exact (peak.expand old).reverse

private def shortcutRank : ScriptClass scope decls → Nat × Nat :=
  Quotient.lift lexRank (fun _ _ same => Prod.ext same.weight_eq (congrArg preorderValue same.preorderWord_eq))

/-- Every compatible shortcut is strictly decreasing on script
classes, including the equal-weight cut-to-ascription case. -/
theorem endpointCutShortcut_quotient_stronglyNormalizing (base : RootRelation) (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep (endpointCutShortcutRules base host) first next) := by
  refine Subrelation.wf ?_ (InvImage.wf shortcutRank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  rintro _ _ ⟨source, target, move, rfl, rfl⟩
  exact (move.decreasesLex (endpointCutShortcut_decreases base host)).toProdLex

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
