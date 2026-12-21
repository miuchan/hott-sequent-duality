import CubicalLexicalDirectKanScriptJoins
import CubicalLexicalDirectEndpointScriptRepair

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- Add the structural and annotation computations to a supplied
directed core. -/
def scriptComputationWithCore (host : Host) (core : RootRelation) : RootRelation :=
  mixedSourceRules
    (withAscriptionAliases
      (withIdentityFusion (withIdentityAscriptions core host) host)
      host writtenFormationRank)

/-- These directed computations retain the checked repair of endpoint
forks, all typed fusion operations, identities, aliases and annotation
steps. Changing the spelling of a beta script is quotient equality. -/
def scriptComputationRules (host : Host) : RootRelation :=
  scriptComputationWithCore host (withScriptEndpointRepair host)

theorem scriptComputationWithCore_replay (host : Host) {core : RootRelation} (replay : RootScriptReplay core) :
    RootScriptReplay (scriptComputationWithCore host core) :=
  RootScriptReplay.withAnnotations (RootScriptReplay.withAscriptionAliases
    (RootScriptReplay.withIdentityFusion
      (RootScriptReplay.withIdentityAscriptions replay host) host)
    host writtenFormationRank)

theorem scriptComputationWithCore_sound (host : Host) {core : RootRelation} (sound : RootSound core host)
    (annotationSound : RootSound annotationRules host) : RootSound (scriptComputationWithCore host core) host :=
  mixedSource_sound (withAscriptionAliases_sound writtenFormationRank
    (withIdentityFusion_sound (withIdentityAscriptions_sound sound))) annotationSound

theorem scriptComputationReplay (host : Host) : RootScriptReplay (scriptComputationRules host) :=
  scriptComputationWithCore_replay host (withScriptEndpointRepair_scriptReplay host)

theorem scriptComputation_sound (host : Host) (annotationSound : RootSound annotationRules host) :
    RootSound (scriptComputationRules host) host :=
  scriptComputationWithCore_sound host (withScriptEndpointRepair_sound host) annotationSound

private theorem ScriptEquivalent.computationRankFields {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : first.preorderWord = next.preorderWord ∧
      ascriptionCost writtenFormationRank first = ascriptionCost writtenFormationRank next ∧
      first.annotationWeight = next.annotationWeight := by
  induction same with
  | symm _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans _ _ first next => exact ⟨first.1.trans next.1, first.2.1.trans next.2.1, first.2.2.trans next.2.2⟩
  | compose _ _ _ _ cap walls =>
    have words := funext (fun i => (walls i).1)
    have costs := funext (fun i => (walls i).2.1)
    have annotations := funext (fun i => (walls i).2.2)
    simp only [preorderWord, ascriptionCost, annotationWeight, cap.1, cap.2.1, cap.2.2, words, costs, annotations, and_self]
  | _ => simp_all [preorderWord, ascriptionCost, annotationWeight] <;> exact ⟨rfl, rfl, rfl⟩

abbrev ComputationRank := ((Nat × Nat) × Nat) × Nat

abbrev ComputationOrder := Prod.Lex (Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt) Nat.lt

def computationRank (written : CutSource scope decls) : ComputationRank :=
  (ascriptionRank writtenFormationRank written, written.annotationWeight)

private theorem ScriptEquivalent.computationRank_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : computationRank first = computationRank next := by
  obtain ⟨words, costs, annotations⟩ := same.computationRankFields
  exact Prod.ext (Prod.ext (Prod.ext same.weight_eq (congrArg preorderValue words)) costs) annotations

private theorem inner_decreases (host : Host) {core : RootRelation} (decreases : RootLexDecreasing core) :
    RootLexDecreasing (withIdentityFusion (withIdentityAscriptions core host) host) := by
  intro _ _ _ _ _ _ step
  exact step.elim (withIdentityAscriptions_decreases decreases)
    IdentityFusionRoot.decreases

private theorem computationRank_decreases {core : RootRelation} (decreases : RootLexDecreasing core)
    {first next : CutSource scope decls}
    (step : ContextStep (scriptComputationWithCore host core) first next) :
    ComputationOrder (computationRank next) (computationRank first) := by
  rcases step.splitMixedSource with core | annotation
  · exact .left _ _ (core.ascriptionRank_decreases writtenFormationRank (inner_decreases host decreases))
  · obtain ⟨costs, _⟩ := annotation.annotation_canonicalCosts
    rcases Nat.lt_or_eq_of_le costs with smaller | equal
    · apply Prod.Lex.left
      change Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt
        (next.lexRank, ascriptionCost writtenFormationRank next) (first.lexRank, ascriptionCost writtenFormationRank first)
      rw [annotation.annotation_lexRank_eq]
      exact .right _ smaller
    · have sameRank : ascriptionRank writtenFormationRank next = ascriptionRank writtenFormationRank first :=
        Prod.ext annotation.annotation_lexRank_eq.symm equal
      change ComputationOrder (ascriptionRank writtenFormationRank next, next.annotationWeight)
        (ascriptionRank writtenFormationRank first, first.annotationWeight)
      rw [sameRank]
      exact .right _ annotation.annotation_decreases

def quotientComputationRank : ScriptClass scope decls → ComputationRank :=
  Quotient.lift computationRank (fun _ _ same => ScriptEquivalent.computationRank_eq same)

theorem computationOrder_wellFounded : WellFounded ComputationOrder :=
  (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf

theorem QuotientScriptStep.computationWithCoreRank_lt {core : RootRelation} (decreases : RootLexDecreasing core)
    {first next : ScriptClass scope decls}
    (step : QuotientScriptStep (scriptComputationWithCore host core) first next) :
    ComputationOrder (quotientComputationRank next) (quotientComputationRank first) := by
  obtain ⟨_, _, move, rfl, rfl⟩ := step
  exact computationRank_decreases decreases move

private theorem ComputationOrder.weight_le {first next : ComputationRank}
    (step : ComputationOrder next first) : next.1.1.1 ≤ first.1.1.1 := by
  cases step with
  | right => exact Nat.le_refl _
  | left _ _ compared =>
    cases compared with
    | right => exact Nat.le_refl _
    | left _ _ compared =>
      cases compared with
      | right => exact Nat.le_refl _
      | left _ _ less => exact Nat.le_of_lt less

theorem QuotientScriptStep.computationWithCoreWeight_le {core : RootRelation} (decreases : RootLexDecreasing core)
    {first next : ScriptClass scope decls}
    (step : QuotientScriptStep (scriptComputationWithCore host core) first next) :
    scriptClassWeight next ≤ scriptClassWeight first := by
  obtain ⟨_, _, move, rfl, rfl⟩ := step
  exact (computationRank_decreases decreases move).weight_le

theorem QuotientScriptStep.computationWeight_le {first next : ScriptClass scope decls}
    (step : QuotientScriptStep (scriptComputationRules host) first next) :
    scriptClassWeight next ≤ scriptClassWeight first :=
  step.computationWithCoreWeight_le (withScriptEndpointRepair_decreases host)

theorem scriptComputationWithCore_stronglyNormalizing (host : Host) {core : RootRelation}
    (decreases : RootLexDecreasing core) :
    WellFounded (fun next first : ScriptClass scope decls =>
      QuotientScriptStep (scriptComputationWithCore host core) first next) :=
  Subrelation.wf (fun move => QuotientScriptStep.computationWithCoreRank_lt decreases move)
    (InvImage.wf quotientComputationRank computationOrder_wellFounded)

theorem scriptComputation_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep (scriptComputationRules host) first next) :=
  scriptComputationWithCore_stronglyNormalizing host (withScriptEndpointRepair_decreases host)

/-- The checked empty-face equations are used for joins over a false
face. Steps of this augmented relation reflect at arbitrary scripts. -/
def scriptComputationsWithEmpty (host : Host) : RootRelation :=
  ⟨fun first next => (scriptComputationRules host).moves first next ∨ EmptyFaceRoot host first next⟩

theorem scriptComputationsWithEmpty_replay (host : Host) :
    RootScriptReplay (scriptComputationsWithEmpty host) :=
  RootScriptReplay.withEmptyFaceEquations (scriptComputationReplay host) host

private theorem ordinary_into_scriptComputation {first next : CutSource scope decls}
    (step : (withOrdinaryRootJoins host writtenFormationRank).moves first next) :
    (scriptComputationRules host).moves first next := by
  rcases step with (repair | erase) | alias
  · exact .inl (.inl (.inl (.inl (withEndpointRepair_intoScriptRepair host repair))))
  · exact .inl (.inl (.inl (.inr erase)))
  · exact .inl (.inr alias)

/-- A canonical mixed computation on the quotient replays in the
strictly descending script system from any prescribed representative.
The only steps that disappear are script resets. -/
theorem canonicalMixed_path_replays {first next : ScriptClass scope decls}
    (path : ReductionPath (QuotientScriptStep (mixedSourceRules (canonicalSourceWithFusionBridge host))) first next)
    {written : CutSource scope decls} (starts : scriptClass written = first) :
    ∃ found, ContextSteps (scriptComputationRules host) written found ∧ scriptClass found = next := by
  apply QuotientScriptStep.pathAtRepresentative (scriptComputationReplay host) _ starts
  apply QuotientScriptStep.mapPathDroppingScripts _ path
  intro _ _ _ _ _ _ step
  rcases step with ((ordinary | reset) | bridge) | annotation
  · exact .inl (ordinary_into_scriptComputation ordinary)
  · exact .inr reset.scriptEquivalent
  · exact .inl (.inl (.inl (.inr bridge)))
  · exact .inl (.inr annotation)

private theorem kan_join_into_script_computations {first next : CutSource scope decls}
    (joined : ScriptJoin (canonicalWithEmptyEquations host) first next) :
    ScriptJoin (scriptComputationsWithEmpty host) first next := by
  obtain ⟨common, left, right⟩ := joined.quotient
  apply (ScriptJoin.iff_quotientJoin (scriptComputationsWithEmpty_replay host) first next).mpr
  have transport {start finish : ScriptClass scope decls}
      (path : ReductionPath (QuotientScriptStep (canonicalWithEmptyEquations host)) start finish) :
      ReductionPath (QuotientScriptStep (scriptComputationsWithEmpty host)) start finish := by
    apply QuotientScriptStep.mapPathDroppingScripts _ path
    intro _ _ _ _ _ _ step
    rcases step with (ordinary | reset) | empty
    · exact .inl (.inl (ordinary_into_scriptComputation ordinary))
    · exact .inr reset.scriptEquivalent
    · exact .inl (.inr empty)
  exact ⟨common, transport left, transport right⟩

theorem PrincipalRoot.scriptComputations_join_or_distinctKan {source left right : CutSource scope decls}
    (first : PrincipalRoot host source left) (next : PrincipalRoot host source right) :
    ScriptJoin (scriptComputationsWithEmpty host) left right ∨ DistinctKanScriptPeak host source left right :=
  (first.join_mod_scripts_or_distinctKan next).imp kan_join_into_script_computations id

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
