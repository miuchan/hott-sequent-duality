import CubicalLexicalAnchoredSelectedPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {host : Host} {profile : PrincipalSelectionProfile host}

/-- Retain the original checked Path endpoint and its exact reading
at the actual selected cut descendant. The path relates the actual
beta representative and descendant in the old script conversion. -/
structure CutEndpointWitness (profile : PrincipalSelectionProfile host) (source target : CutSource scope decls) where
  beta : CutSource scope decls
  goal : ExpectedType context
  entry : EndpointSpelling host beta goal
  covered : CoveredNamedEndpoint host beta goal target
  moves : ScriptClassConversion profile.withOuterEndpointRepairs (scriptClass beta) (scriptClass source)
  original : SurfaceReading scope
  originalAt : Derives host entry.term original
  current : SurfaceReading scope
  currentAt : Derives host source current
  read : original.inferredMember = current.inferredMember
  expected : inferredExpected current.inferredMember = goal

namespace CutEndpointWitness

variable {source first next : CutSource scope decls}

private theorem reverseClasses {rule : RootRelation} {first next : ScriptClass scope decls}
    (path : ScriptClassConversion rule first next) : ScriptClassConversion rule next first := by
  induction path with
  | refl => exact .refl _
  | more edge _ rest => exact rest.trans (.single (edge.elim Or.inr Or.inl))

/-- Two actual recovered histories at one cut may have different
original beta sources. Checking their common descendant identifies
the exact type and its formation, and their real paths supply the
source conversion needed to transport the endpoint certificates. -/
theorem sameCut_join (left : CutEndpointWitness profile source first)
    (right : CutEndpointWitness profile source next) (tests : AscriptionGoalTests host) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) first next := by
  have goalEq : right.goal = left.goal := right.expected.symm.trans
    ((congrArg (fun read => inferredExpected read.inferredMember)
      (sameReading right.currentAt left.currentAt)).trans left.expected)
  have covered : CoveredNamedEndpoint host right.beta left.goal next :=
    (congrArg (fun goal => CoveredNamedEndpoint host right.beta goal next) goalEq).mp right.covered
  have compared := right.moves.trans (reverseClasses left.moves)
  exact left.covered.join (covered.transfer profile left.entry compared) profile left.entry (tests decls left.goal)

/-- Recheck a competing named result against the actual Path fork.
The exact typed reading is used to reconstruct a principal endpoint
certificate. The join still uses the original directed endpoint rules. -/
theorem checkedName_join (cut : CutEndpointWitness profile source next)
    {written : Expr .formation n scope.dimensionCount} {label : Nat} {goal : ExpectedType context}
    (formed : Forms host scope decls written ⟨goal, none⟩)
    {namedReading : SurfaceReading scope}
    (namedAt : Derives host (.ascribeBuilt (decls := decls) written (.name label)) namedReading)
    (agrees : cut.current.inferredMember = namedReading.inferredMember) (tests : AscriptionGoalTests host) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) (.ascribeBuilt written (.name label)) next := by
  obtain ⟨replacement⟩ := cut.entry.endpoint.fork.transfer_endpoint formed cut.originalAt namedAt (cut.read.trans agrees)
  obtain ⟨_, selected, operand, conversion⟩ := Derives.ascribed_operand formed namedAt
  have read := (congrArg SurfaceReading.inferredMember (sameReading namedAt (.ascribeBuilt formed operand conversion))).trans
    selected.literalReading
  have goalEq : goal = cut.goal := (congrArg inferredExpected (agrees.trans read)).symm.trans cut.expected
  cases goalEq
  let endpoint : EndpointSpelling host cut.beta cut.goal :=
    ⟨written, ⟨label, cut.entry.endpoint.fromBeta, replacement, cut.entry.endpoint.scripts⟩, ⟨none, formed⟩⟩
  exact (CoveredNamedEndpoint.original endpoint).join cut.covered profile cut.entry (tests decls cut.goal)

end CutEndpointWitness

namespace LostNamedEndpointRoot

/-- Instantiate the cut endpoint witness at any real selected descendant,
including the original cut via the reflexive path. -/
theorem atCutDescendant {source endpoint current : CutSource scope decls}
    (root : LostNamedEndpointRoot profile source endpoint)
    (later : ContextSteps profile.selectedAscriptionAliasRules source current) :
    Nonempty (CutEndpointWitness profile current endpoint) := by
  cases root with
  | @replay c n s ds beta target goal entry line earlier _ covered =>
    obtain ⟨checked⟩ := entry.endpoint.fork.exact
    have visited := earlier.trans later
    obtain ⟨now, reached, read⟩ := (ContextSteps.toEquality visited profile.selectedAscriptionAlias_sound).transport checked.sourceAt
    obtain ⟨_, selected, operand, conversion⟩ := Derives.ascribed_operand entry.annotation.accepts checked.targetAt
    have atGoal := (congrArg SurfaceReading.inferredMember
      (sameReading checked.targetAt (.ascribeBuilt entry.annotation.accepts operand conversion))).trans selected.literalReading
    have sameRead := checked.reads.symm.trans read
    have expected : inferredExpected now.inferredMember = goal :=
      congrArg inferredExpected (sameRead.symm.trans atGoal)
    have performed : ScriptClassConversion profile.withOuterEndpointRepairs
        (scriptClass entry.endpoint.fromBeta) (scriptClass current) :=
      visited.lift scriptClass (fun step => .single (.inl
        ⟨_, _, step.weakenRoots (nextRule := profile.withOuterEndpointRepairs) Or.inl, rfl, rfl⟩))
    have scripts : scriptClass entry.endpoint.fromBeta = scriptClass beta :=
      Quotient.sound (s := scriptSetoid s ds) entry.endpoint.scripts
    exact ⟨⟨beta, goal, entry, covered, scripts ▸ performed, checked.after, checked.targetAt, now, reached, sameRead, expected⟩⟩

end LostNamedEndpointRoot

namespace FollowRecoveredRoot

variable {catalogue : LostEndpointCatalogue}

theorem cutEndpointWitness {source endpoint : CutSource scope decls} (step : FollowRecoveredRoot catalogue profile source endpoint) :
    Nonempty (CutEndpointWitness profile source endpoint) := by
  cases step with
  | follow original chosen =>
    exact (catalogue.recovered_sound profile original).atCutDescendant (chosen.lift id (fun edge => .single
      (edge.weakenRoots (nextRule := profile.selectedAscriptionAliasRules) (fun prior => .inl (.inl prior)))))

/-- The finite continuation records can be prepared from distinct
eligible roots and still have a literal common endpoint. -/
theorem sameCut_join {source first next : CutSource scope decls}
    (left : FollowRecoveredRoot catalogue profile source first) (right : FollowRecoveredRoot catalogue profile source next)
    (tests : AscriptionGoalTests host) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) first next := by
  obtain ⟨before⟩ := left.cutEndpointWitness
  obtain ⟨after⟩ := right.cutEndpointWitness
  exact before.sameCut_join after tests

end FollowRecoveredRoot

/-- The two recovery heads retained by the combined phases. This
view covers both a direct finite match and a recorded continuation. -/
def RecoveryAtCut (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile host)
    (source target : CutSource scope decls) : Prop :=
  (catalogue.recoveredRules profile).moves source target ∨ FollowRecoveredRoot catalogue profile source target

theorem RecoveryAtCut.expands {catalogue : LostEndpointCatalogue} {source target : CutSource scope decls}
    (recovered : RecoveryAtCut catalogue profile source target) :
    SourceConversion (catalogue.contextualRules profile) source target :=
  recovered.elim (fun root => .single (.inl (.root (.inr root)))) FollowRecoveredRoot.expands

theorem RecoveryAtCut.sameCut_converts {catalogue : LostEndpointCatalogue} {source first next : CutSource scope decls}
    (left : RecoveryAtCut catalogue profile source first) (right : RecoveryAtCut catalogue profile source next) :
    SourceConversion (catalogue.contextualRules profile) first next :=
  left.expands.reverse.trans right.expands

theorem RecoveryAtCut.witness {catalogue : LostEndpointCatalogue} {source target : CutSource scope decls}
    (recovered : RecoveryAtCut catalogue profile source target) :
    Nonempty (CutEndpointWitness profile source target) :=
  recovered.elim (fun root => (catalogue.recovered_sound profile root).atCutDescendant (.refl _))
    FollowRecoveredRoot.cutEndpointWitness

theorem RecoveryAtCut.sameCut_join {catalogue : LostEndpointCatalogue} {source first next : CutSource scope decls}
    (leftRoot : RecoveryAtCut catalogue profile source first) (rightRoot : RecoveryAtCut catalogue profile source next)
    (tests : AscriptionGoalTests host) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) first next := by
  obtain ⟨left⟩ := leftRoot.witness
  obtain ⟨right⟩ := rightRoot.witness
  exact left.sameCut_join right tests

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin)

variable {parameters : Presheaf.{0}} {names : AnchoredNames parameters} {host : Host}
variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {profile : PrincipalSelectionProfile (names.install host)}

private def initialPull {c : Presheaf.{0}} {type : Small c} : Derivation c type → Prop
  | .pull _ _ => True
  | _ => False

private theorem cut_is_pull {ctx : SubstitutionContext} {term : CutSource ctx.source ctx.sourceDecls}
    {reading : SurfaceReading ctx.target} (accepted : Derives host (.cut ctx term) reading) :
    initialPull reading.formation := by
  have result := accepted.accepts
  simp only [eliminate, Option.map_eq_some_iff] at result
  obtain ⟨prior, _, rfl⟩ := result
  exact (congrArg (fun value : InferredMember ctx.new => initialPull value.formation)
    (prior.pull_reading ctx.target ctx.geometry.map)).mpr True.intro

private theorem pullFormation_none {written : Expr .formation n scope.dimensionCount}
    {result : Lexical.TypeReading context} (formed : Forms host scope decls written result)
    (pull : initialPull result.expected.form) : result.canonicalPath = none := by
  cases formed with
  | typeName _ => rfl
  | pi => exact pull.elim
  | sigma => exact pull.elim
  | path => exact pull.elim
  | decode => exact pull.elim
  | glue => exact pull.elim

/-- Identity recovery from the same cut may preserve a different name
and a different written type. The identity and anchored derivations
recheck that name at the original Path boundary. -/
theorem identityAndEndpointCut_join (stable : CarrierConversions host.lexical.conversions)
    {source anchored endpoint : CutSource scope decls}
    (identity : IdentityRecovery names host source anchored)
    (recovered : CutEndpointWitness profile source endpoint)
    (tests : AscriptionGoalTests (names.install host)) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) anchored endpoint := by
  cases identity with
  | repair type dropped anchor =>
    obtain ⟨checked⟩ := dropped.exact
    have converts : ContextualEquality (names.install host) source anchored :=
      (ContextualEquality.principal checked).symm.trans (names.eraseRules_sound stable anchor)
    obtain ⟨_, namedAt, agrees⟩ := converts.transport recovered.currentAt
    cases anchor with
    | erase chain size checkedAt =>
      cases chain with
      | name => exact (Nat.lt_irrefl 1 size).elim
      | cut commutes inner =>
        cases dropped with
        | erase formed typed query =>
          rename_i goal metadata selected
          have actual := (congrArg initialPull selected.formation).mp (cut_is_pull typed)
          have clean := pullFormation_none formed actual
          change metadata = none at clean
          have noMetadata := (congrArg (fun option => Forms (names.install host) _ _ type ⟨goal, option⟩) clean).mp formed
          exact recovered.checkedName_join noMetadata namedAt agrees tests

/-- Both the direct and continued catalogue roots join the actual
anchored identity-recovery root at their shared current cut. -/
theorem recoveryRootIdentityPeak (stable : CarrierConversions host.lexical.conversions)
    {catalogue : LostEndpointCatalogue} {source first next : CutSource scope decls}
    (identity : IdentityRecovery names host source first)
    (recovery : RecoveryAtCut catalogue profile source next)
    (tests : AscriptionGoalTests (names.install host)) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges) first next := by
  obtain ⟨recovered⟩ := recovery.witness
  exact identityAndEndpointCut_join stable identity recovered tests

/-- A source conversion certificate in the original joint calculus
can be retained alongside the canonical critical-pair join. -/
theorem recoveryRootIdentity_converts
    {catalogue : LostEndpointCatalogue} {source first next : CutSource scope decls}
    (identity : IdentityRecovery names host source first)
    (recovery : RecoveryAtCut catalogue profile source next) :
    SourceConversion (names.jointRules host catalogue profile) first next := by
  have performed := SourceConversion.convert_via_roots
    (rule := catalogue.contextualRules profile) (targetRule := names.jointRules host catalogue profile)
    (fun edge => .single (.inl (.root (.inr edge)))) recovery.expands
  exact (identity.expands (catalogue := catalogue) (profile := profile)).reverse.trans performed

/-- Additional repairs may start at a cut, a written ascription, or
a bare name. None of these heads is the selected eliminator or its
visible principal introduction. -/
inductive CompatibleRepairHead : {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} →
    {ds : VariableDeclarations s} → CutSource s ds → Prop
  | prior {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
      {source : CutSource s ds} : RepairShell source → CompatibleRepairHead source
  | name {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
      (label : Nat) : CompatibleRepairHead (.name (decls := ds) label)

/-- A sound root extension with intact principal heads. The fields
describe actual scoped roots, independent of how they are selected. -/
structure RetargetsCore {host : Host} (profile : PrincipalSelectionProfile host) (rule : RootRelation) where
  selected : ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
    {first next : CutSource s ds}, profile.selectedMoves first next → rule.moves first next
  ascription : ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
    {first next : CutSource s ds}, (ascriptionComputationRules host).moves first next → rule.moves first next
  sound : RootSound rule host
  view : ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
    {first next : CutSource s ds}, rule.moves first next →
      profile.selectedMoves first next ∨ (ascriptionComputationRules host).moves first next ∨ CompatibleRepairHead first

namespace RetargetsCore

variable {chosenHost : Host} {selected : PrincipalSelectionProfile chosenHost} {rule : RootRelation}
variable (repair : RetargetsCore selected rule)
include repair

private theorem excludes_intro : ExcludesPrincipalIntro rule := by
  intro _ _ _ _ _ _ edge shell
  rcases repair.view edge with operation | ascribed | additional
  · cases selected.selected_principal operation <;> exact shell
  · rcases ascribed with (ordinary | code) | exposure
    · cases ordinary; exact shell
    · cases code; exact shell
    · cases exposure; exact shell
  · cases additional with
    | prior shellAt => cases shellAt <;> exact shell
    | name => exact shell

private theorem selected_unique {source first next : CutSource scope decls}
    (choice : selected.selectedMoves source first) (other : rule.moves source next) : first = next := by
  rcases repair.view other with chosen | ascribed | additional
  · exact Option.some.inj (choice.symm.trans chosen)
  · rcases ascribed with (ordinary | code) | exposure
    · cases ordinary; cases selected.selected_principal choice
    · cases code; cases selected.selected_principal choice
    · cases exposure; cases selected.selected_principal choice
  · cases additional with
    | prior shellAt => cases shellAt <;> cases selected.selected_principal choice
    | name => cases selected.selected_principal choice

/-- Actual selected Glue, Kan and the other principal contractions
commute with a compatible step in this sound repair extension. -/
theorem principalPeak {source first next : CutSource scope decls}
    (choice : selected.selectedMoves source first) (other : ContextStep rule source next) :
    ReductionJoin (ContextStep rule) first next :=
  selected.selected_rootPeak_with (rule := rule) repair.selected repair.sound
    repair.excludes_intro repair.selected_unique choice other

private theorem code_view {code : Expr .code n scope.dimensionCount} {body next : CutSource scope decls}
    (edge : rule.moves (.ascribeBuiltCode code body) next) :
    (ascriptionComputationRules chosenHost).moves (.ascribeBuiltCode code body) next := by
  rcases repair.view edge with chosen | ascribed | additional
  · cases selected.selected_principal chosen
  · exact ascribed
  · cases additional with
    | prior shellAt => cases shellAt

theorem codePeak {code : Expr .code n scope.dimensionCount} {body first next : CutSource scope decls}
    (choice : IdentityCodeAscriptionRoot chosenHost (.ascribeBuiltCode code body) first ∨
      CodeAscriptionExposureRoot chosenHost (.ascribeBuiltCode code body) first)
    (other : ContextStep rule (.ascribeBuiltCode code body) next) :
    ReductionJoin (ContextStep rule) first next :=
  ascriptionComputation_rootPeak_with repair.ascription repair.sound
    (choice.elim (fun identity => .inl (.inr identity)) Or.inr) (fun edge => repair.code_view edge) other

theorem identityProperPeak {type : Expr .formation n scope.dimensionCount} {body moved : CutSource scope decls}
    (choice : IdentityAscriptionRoot chosenHost (.ascribeBuilt type body) body)
    (other : ContextSteps rule body moved) :
    ReductionJoin (ContextStep rule) body (.ascribeBuilt type moved) :=
  choice.child_join repair.sound (fun edge => repair.ascription (.inl (.inl edge))) other

end RetargetsCore

section Continued

variable (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)
variable (endpoints : EndpointMergeCatalogue (names.repairedRules host catalogue profile offers tests) (names.install host))
variable (spines : SpineMergeCatalogue (names.repairedRules host catalogue profile offers tests))
variable (continuations : RecoveryContinuationCatalogue catalogue profile)

theorem recoveryContinuationRootSound (stable : CarrierConversions host.lexical.conversions) :
    RootSound (names.continuedRules host catalogue profile offers tests endpoints spines continuations) (names.install host) := by
  intro _ _ _ _ first next edge
  have performed : SourceConversion (names.continuedRules host catalogue profile offers tests endpoints spines continuations)
      first next := .single (.inl (.root edge))
  exact ((names.continuedConversion_iff host catalogue profile offers tests endpoints spines continuations _ _).mp performed).toEquality
    (names.combinedRootSound host catalogue profile offers tests endpoints spines stable)

/-- The continuation calculator supports the same principal and
administrative replay theorems on its actual contextual rule set. -/
theorem continuedRetargetsCore (stable : CarrierConversions host.lexical.conversions) :
    RetargetsCore profile (names.continuedRules host catalogue profile offers tests endpoints spines continuations) := by
  refine ⟨?_, ?_, names.recoveryContinuationRootSound host catalogue profile offers tests endpoints spines continuations stable, ?_⟩
  · intro _ _ _ _ _ _ edge
    exact .inl (.inl (.inr (.inl (profile.selectedAscription_moves_iff.mpr (.inl edge)))))
  · intro _ _ _ _ _ _ edge
    exact .inl (.inl (.inr (.inl (profile.selectedAscription_moves_iff.mpr (.inr edge)))))
  · intro _ _ _ _ _ _ edge
    rcases edge with prior | merge | continued
    · rcases names.combinedRoot_view host catalogue profile offers tests endpoints spines (.inl prior) with
        chosen | administration | shell
      · exact .inl chosen
      · exact .inr (.inl administration)
      · exact .inr (.inr (.prior shell))
    · rcases names.combinedRoot_view host catalogue profile offers tests endpoints spines (.inr merge) with
        chosen | administration | shell
      · exact .inl chosen
      · exact .inr (.inl administration)
      · exact .inr (.inr (.prior shell))
    · exact .inr (.inr (.prior (continuations.checked continued).cutShell))

end Continued

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
