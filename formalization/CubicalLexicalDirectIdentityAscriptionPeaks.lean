import CubicalLexicalDirectCanonicalSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionJoin)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host} {rule : RootRelation}

def IncludesIdentityAscription (rule : RootRelation) (host : Host) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {source target : CutSource scope decls},
    IdentityAscriptionRoot host source target → rule.moves source target

theorem canonicalSource_includesIdentityAscription (host : Host) :
    IncludesIdentityAscription (canonicalSourceRules host) host :=
  fun move => .inl (.inl (.inr move))

theorem IdentityAscriptionRoot.targets_equal {source left right : CutSource scope decls}
    (first : IdentityAscriptionRoot host source left) (next : IdentityAscriptionRoot host source right) :
    left = right := by
  cases first
  cases next
  rfl

private theorem matchingSurfaceAt {type : Small context} {form : Derivation context type} (original : SurfaceAt scope form)
    (after : SurfaceReading scope) (same : (SurfaceReading.ofDecorated original.term).inferredMember = after.inferredMember) :
    ∃ moved : SurfaceAt scope form, after = .ofDecorated moved.term ∧
      original.term.read.formation = moved.term.read.formation := by
  cases after with
  | mk nextType member term =>
    have types : type = nextType := congrArg InferredMember.type same
    subst nextType
    have forms : original.term.read.formation = term.read.formation :=
      eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.2
    exact ⟨⟨member, term, forms.symm.trans original.formation⟩, rfl, forms⟩

/-- The actual transported body retains its exact formation. The
original identity query still applies at that formation. -/
theorem IdentityAscriptionRoot.replayBody
    {written : Expr .formation count scope.dimensionCount} {body next : CutSource scope decls}
    (erase : IdentityAscriptionRoot host (.ascribeBuilt written body) body)
    (same : ContextualEquality host body next) :
    IdentityAscriptionRoot host (.ascribeBuilt written next) next := by
  cases erase with
  | erase formed accepted identity =>
    rename_i goal metadata checked
    obtain ⟨read, movedAt, reads⟩ := same.transport accepted
    obtain ⟨moved, rfl, sameForm⟩ := matchingSurfaceAt checked read reads
    have identityNext : host.lexical.conversions.query moved.term.read.formation goal.form =
        some (FibrantIso.identity goal.type) := by
      rw [← sameForm]
      exact identity
    exact .erase formed movedAt identityNext

theorem IdentityAscriptionRoot.child_join
    {written : Expr .formation count scope.dimensionCount} {body next : CutSource scope decls}
    (erase : IdentityAscriptionRoot host (.ascribeBuilt written body) body)
    (sound : RootSound rule host) (includes : IncludesIdentityAscription rule host)
    (steps : ContextSteps rule body next) :
    ReductionJoin (ContextStep rule) body (.ascribeBuilt written next) :=
  ⟨next, steps, .single (.root (includes (erase.replayBody (steps.toEquality sound))))⟩

/-- Both roots tested the old written type. Determinism identifies
its literal goal, including the formation used in the identity query.
The alias's accepted new spelling can use the same identity query. -/
theorem IdentityAscriptionRoot.replayAlias {rank : FormationRank}
    {source bare renamed : CutSource scope decls}
    (erase : IdentityAscriptionRoot host source bare) (alias : AscriptionAliasRoot host rank source renamed) :
    IdentityAscriptionRoot host renamed bare := by
  cases erase with
  | erase formed accepted identity =>
    cases alias with
    | changeType oldType newType operand chosen smaller =>
      have same := Option.some.inj (formed.accepts.symm.trans oldType.accepts)
      cases same
      exact .erase newType accepted identity

theorem IdentityAscriptionRoot.alias_join {rank : FormationRank}
    {source bare renamed : CutSource scope decls}
    (erase : IdentityAscriptionRoot host source bare) (alias : AscriptionAliasRoot host rank source renamed)
    (includes : IncludesIdentityAscription rule host) :
    ReductionJoin (ContextStep rule) bare renamed :=
  ⟨bare, .refl _, .single (.root (includes (erase.replayAlias alias)))⟩

theorem IdentityAscriptionRoot.canonical_child_join
    {written : Expr .formation count scope.dimensionCount} {body next : CutSource scope decls}
    (erase : IdentityAscriptionRoot host (.ascribeBuilt written body) body)
    (steps : ContextSteps (canonicalSourceRules host) body next) :
    ReductionJoin (ContextStep (canonicalSourceRules host)) body (.ascribeBuilt written next) :=
  erase.child_join (canonicalOrdinaryRules_sound host writtenFormationRank) (canonicalSource_includesIdentityAscription host) steps

theorem IdentityAscriptionRoot.canonical_alias_join {source bare renamed : CutSource scope decls}
    (erase : IdentityAscriptionRoot host source bare)
    (alias : AscriptionAliasRoot host writtenFormationRank source renamed) :
    ReductionJoin (ContextStep (canonicalSourceRules host)) bare renamed :=
  erase.alias_join alias (canonicalSource_includesIdentityAscription host)

/-- Fusion and identity deletion can leave a bare successive cut and
an ascribed composite cut. The original two accepted root witnesses
justify a bridge between those particular residuals. -/
inductive IdentityFusionRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | bridge {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {source bare fused : CutSource scope decls} :
      IdentityAscriptionRoot host source bare → CutFusionRoot host source fused → IdentityFusionRoot host bare fused

theorem IdentityFusionRoot.exact {bare fused : CutSource scope decls}
    (step : IdentityFusionRoot host bare fused) : Nonempty (PrincipalComputation host bare fused) := by
  cases step with
  | bridge erase fuse =>
    obtain ⟨first⟩ := erase.exact
    obtain ⟨next⟩ := fuse.exact
    exact ⟨first.joinReadings next⟩

/-- The two residuals have the same constructor weight. The bridge
goes from the outer cut to the outer ascription. -/
theorem IdentityFusionRoot.decreases {bare fused : CutSource scope decls}
    (step : IdentityFusionRoot host bare fused) : LexRankLt fused bare := by
  cases step with
  | bridge erase fuse =>
    cases erase with
    | erase originalAt accepted identity =>
      rename_i original written originalMetadata checked
      cases fuse with
      | type premises fusedAt =>
        rename_i first body goal metadata replacement geometry
        exact cutAboveAscribe (first.next scope decls geometry) written (.cut first body)
          (.cut (first.thenDo scope decls geometry) body) rfl

def identityFusionRules (host : Host) : RootRelation := ⟨IdentityFusionRoot host⟩

def withIdentityFusion (base : RootRelation) (host : Host) : RootRelation :=
  ⟨fun source target => base.moves source target ∨ IdentityFusionRoot host source target⟩

theorem withIdentityFusion_sound {base : RootRelation} (sound : RootSound base host) :
    RootSound (withIdentityFusion base host) host := by
  intro _ _ _ _ _ _ move
  rcases move with prior | bridge
  · exact sound prior
  · obtain ⟨calculation⟩ := bridge.exact
    exact .principal calculation

def IncludesIdentityFusion (rule : RootRelation) (host : Host) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {source target : CutSource scope decls},
    IdentityFusionRoot host source target → rule.moves source target

theorem IdentityAscriptionRoot.fusion_join
    {source bare fused : CutSource scope decls}
    (erase : IdentityAscriptionRoot host source bare) (fusion : CutFusionRoot host source fused)
    (includes : IncludesIdentityFusion rule host) :
    ReductionJoin (ContextStep rule) bare fused :=
  ⟨fused, .single (.root (includes (.bridge erase fusion))), .refl _⟩

def canonicalSourceWithFusionBridge (host : Host) : RootRelation :=
  withIdentityFusion (canonicalSourceRules host) host

theorem canonicalSourceWithFusionBridge_sound (host : Host) :
    RootSound (canonicalSourceWithFusionBridge host) host :=
  withIdentityFusion_sound (canonicalOrdinaryRules_sound host writtenFormationRank)

theorem IdentityAscriptionRoot.canonical_fusion_join
    {source bare fused : CutSource scope decls}
    (erase : IdentityAscriptionRoot host source bare) (fusion : CutFusionRoot host source fused) :
    ReductionJoin (ContextStep (canonicalSourceWithFusionBridge host)) bare fused :=
  erase.fusion_join fusion (fun move => .inr move)

private theorem ContextStep.splitIdentityFusion {base : RootRelation} {source target : CutSource scope decls}
    (step : ContextStep (withIdentityFusion base host) source target) :
    ContextStep base source target ∨ ContextStep (identityFusionRules host) source target := by
  induction step with
  | root move => exact move.imp ContextStep.root ContextStep.root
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
  | pathLower family high body _ ih =>
    exact ih.imp (ContextStep.pathLower family high body) (ContextStep.pathLower family high body)
  | pathUpper family low body _ ih =>
    exact ih.imp (ContextStep.pathUpper family low body) (ContextStep.pathUpper family low body)
  | pathBody family low high _ ih =>
    exact ih.imp (ContextStep.pathBody family low high) (ContextStep.pathBody family low high)
  | pathApply position _ ih => exact ih.imp (ContextStep.pathApply position) (ContextStep.pathApply position)
  | glueBase formed part _ ih => exact ih.imp (ContextStep.glueBase formed part) (ContextStep.glueBase formed part)
  | gluePart formed base _ ih => exact ih.imp (ContextStep.gluePart formed base) (ContextStep.gluePart formed base)
  | unglue _ ih => exact ih.imp ContextStep.unglue ContextStep.unglue
  | composeCap family guards walls _ ih =>
    exact ih.imp (ContextStep.composeCap family guards walls) (ContextStep.composeCap family guards walls)
  | composeWall family cap guards index _ others ih =>
    exact ih.imp (fun child => .composeWall family cap guards index child others)
      (fun child => .composeWall family cap guards index child others)

/-- The new bridge drops the first two ranks lexicographically.
The earlier four-component descent still covers every old step. -/
theorem ContextStep.identityFusionRank_decreases {source target : CutSource scope decls}
    (step : ContextStep (canonicalSourceWithFusionBridge host) source target) :
    Prod.Lex (Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt) Nat.lt
      (canonicalOrdinaryRank writtenFormationRank target) (canonicalOrdinaryRank writtenFormationRank source) := by
  rcases step.splitIdentityFusion with prior | bridge
  · exact prior.canonicalOrdinaryRank_decreases
  · exact .left _ _ (.left _ _ (bridge.decreasesLex (fun move => move.decreases)).toProdLex)

theorem canonicalSourceWithFusionBridge_stronglyNormalizing (host : Host) :
    WellFounded (fun target source : CutSource scope decls => ContextStep (canonicalSourceWithFusionBridge host) source target) :=
  Subrelation.wf (fun step => step.identityFusionRank_decreases) (InvImage.wf (canonicalOrdinaryRank writtenFormationRank)
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

/-- In a competing proper step, the changed ascribed body is its
actual child in the original telescope. -/
theorem IdentityAscriptionRoot.canonical_inner_join {source bare target : CutSource scope decls}
    (erase : IdentityAscriptionRoot host source bare)
    (competing : ContextStep (canonicalSourceRules host) source target) :
    (canonicalSourceRules host).moves source target ∨ ReductionJoin (ContextStep (canonicalSourceRules host)) bare target := by
  cases erase with
  | erase formed checked identity =>
    cases competing with
    | root move => exact .inl move
    | ascribeBuilt written child => exact .inr ((IdentityAscriptionRoot.erase formed checked identity).canonical_child_join
        (.single child))

def IncludesCanonicalBetaScript (rule : RootRelation) (host : Host) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {source target : CutSource scope decls},
    CanonicalBetaScriptRoot host source target → rule.moves source target

/-- A body step and normalization of its enclosing beta script
commute. The new body is accepted by exact transport, while the
checked argument and its selected substitution section stay fixed. -/
theorem CanonicalBetaScriptRoot.inner_join_for {source canonical target : CutSource scope decls}
    (reset : CanonicalBetaScriptRoot host source canonical)
    (sound : RootSound rule host) (includes : IncludesCanonicalBetaScript rule host)
    (competing : ContextStep rule source target) :
    rule.moves source target ∨ ReductionJoin (ContextStep rule) canonical target := by
  cases reset with
  | reset head bodyAt argumentAt chosen different =>
    rcases competing.cut_view with root | ⟨body, child, rfl⟩
    · exact .inl root
    · obtain ⟨_, checked, _⟩ := (child.toEquality sound).transport bodyAt
      exact .inr ⟨_, .single (.cut _ child), .single (.root (includes (.reset head checked argumentAt chosen different)))⟩

theorem CanonicalBetaScriptRoot.canonical_inner_join {source canonical target : CutSource scope decls}
    (reset : CanonicalBetaScriptRoot host source canonical)
    (competing : ContextStep (canonicalSourceRules host) source target) :
    (canonicalSourceRules host).moves source target ∨
      ReductionJoin (ContextStep (canonicalSourceRules host)) canonical target :=
  reset.inner_join_for (canonicalOrdinaryRules_sound host writtenFormationRank) (fun move => .inr move) competing

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
