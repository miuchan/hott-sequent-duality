import CubicalLexicalDirectNormalizedEliminators

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- For an already established script step, normalized source
acceptance is exactly what is needed to replay its two unchanged
geometry indices. -/
theorem CanonicalBetaScriptRoot.normalize_exact {before after : CutSource scope decls}
    (step : CanonicalBetaScriptRoot host before after) :
    CanonicalBetaScriptRoot host before.normalizeAnnotations after.normalizeAnnotations ↔
      ∃ reading, eliminate host before.normalizeAnnotations = some reading := by
  constructor
  · intro move
    obtain ⟨calculation⟩ := move.exact
    exact ⟨_, calculation.sourceAt.accepts⟩
  · rintro ⟨reading, accepted⟩
    cases step with
    | reset head old argument chosen different =>
      simp only [normalizeAnnotations, mapAnnotations, eliminate] at accepted
      obtain ⟨child, childAt, _⟩ := Option.map_eq_some_iff.mp accepted
      exact .reset head (eliminate_reflects host _ child childAt) argument chosen different

/-- A rebuilt deletion still requires the normalized body to carry
the exact literal formed goal and to select the actual identity map. -/
theorem normalizeIdentityAscription {written : Expr .formation count scope.dimensionCount}
    {body : CutSource scope decls} {goal : ExpectedType context}
    {path : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls (UniverseReduction.normalize written) ⟨goal, path⟩)
    {checked : SurfaceAt scope goal.form}
    (bodyAt : Derives host body.normalizeAnnotations (.ofDecorated checked.term))
    (identity : host.lexical.conversions.query checked.term.read.formation goal.form =
      some (FibrantIso.identity goal.type)) :
    IdentityAscriptionRoot host (CutSource.ascribeBuilt written body).normalizeAnnotations
      body.normalizeAnnotations :=
  .erase formed bodyAt identity

section Fusion

variable {first : SubstitutionContext}
variable {replacement : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount}
variable {geometry : LexicalSubstitution.Geometry first.target scope replacement}
variable {body : CutSource first.source first.sourceDecls}

/-- The selector reconstructs the two conversion queries at the
actual newly inferred formation. It compares the offered direct
map to the canonical flattening followed by the offered staged map. -/
def checkCutFusionPremises (host : Host) (scope : Telescope context count)
    {replacement : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount}
    (geometry : LexicalSubstitution.Geometry first.target scope replacement)
    (body : CutSource first.source first.sourceDecls) (goal : ExpectedType context)
    (decideIso : ∀ (initial : SurfaceReading first.source),
      DecidableEq (FibrantIso (initial.type.reindex (geometry.map.thenMap first.geometry.map)) goal.type)) :
    Option (CutFusionPremises scope geometry host body goal) :=
  match accepted : eliminate host body with
  | none => none
  | some initial =>
    let stagedForm := Derivation.pull (.pull initial.formation first.geometry.map) geometry.map
    let directForm := Derivation.pull initial.formation (geometry.map.thenMap first.geometry.map)
    match stagedQuery : host.lexical.conversions.query stagedForm goal.form with
    | none => none
    | some staged =>
      match directQuery : host.lexical.conversions.query directForm goal.form with
      | none => none
      | some offered =>
        letI : DecidableEq _ := decideIso initial
        if same : offered = fusedCutConversion first.geometry.map geometry.map staged then
          some ⟨initial, eliminate_reflects host body initial accepted, staged, stagedQuery,
            directQuery.trans (congrArg some same)⟩
        else none

theorem checkCutFusionPremises_exact (host : Host) (goal : ExpectedType context)
    (decideIso : ∀ (initial : SurfaceReading first.source),
      DecidableEq (FibrantIso (initial.type.reindex (geometry.map.thenMap first.geometry.map)) goal.type)) :
    (checkCutFusionPremises host scope geometry body goal decideIso).isSome = true ↔
      Nonempty (CutFusionPremises scope geometry host body goal) := by
  constructor
  · cases found : checkCutFusionPremises host scope geometry body goal decideIso with
    | none => simp
    | some premises => exact fun _ => ⟨premises⟩
  · rintro ⟨premises⟩
    rcases premises with ⟨initial, checked, staged, stagedQuery, directQuery⟩
    unfold checkCutFusionPremises
    split
    next failed => cases failed.symm.trans checked.accepts
    next raw found =>
      have sameRaw : raw = initial := Option.some.inj (found.symm.trans checked.accepts)
      subst raw
      dsimp only
      split
      next failed => cases failed.symm.trans stagedQuery
      next staged' foundStaged =>
        have sameStaged : staged' = staged := Option.some.inj (foundStaged.symm.trans stagedQuery)
        subst staged'
        split
        next failed => cases failed.symm.trans directQuery
        next offered foundDirect =>
          have same := Option.some.inj (foundDirect.symm.trans directQuery)
          simp [same]

/-- Annotation normalization retains both cut contexts literally.
The chosen type formation and the two conversions are rechecked
on the normalized payload before recovering the actual fusion. -/
theorem CutFusionPremises.normalizedType {goal : ExpectedType context}
    (premises : CutFusionPremises scope geometry host body.normalizeAnnotations goal)
    {written : Expr .formation count scope.dimensionCount}
    {path : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls (UniverseReduction.normalize written) ⟨goal, path⟩) :
    CutFusionRoot host (CutSource.ascribeBuilt written (stagedCuts scope decls geometry body)).normalizeAnnotations
      (CutSource.ascribeBuilt written (fusedCut scope decls geometry body)).normalizeAnnotations :=
  .type premises formed

theorem CutFusionPremises.normalizedCode {read : Reading context}
    (premises : CutFusionPremises scope geometry host body.normalizeAnnotations read.formed.expected)
    {written : Expr .code count scope.dimensionCount}
    (formed : Forms host scope decls (UniverseReduction.normalize written) read) :
    CutFusionRoot host (CutSource.ascribeBuiltCode written (stagedCuts scope decls geometry body)).normalizeAnnotations
      (CutSource.ascribeBuiltCode written (fusedCut scope decls geometry body)).normalizeAnnotations :=
  .code premises formed

/-- The existing calibrated fusion bridge also replays. The new
identity query is only needed at the common normalized source. -/
theorem CutFusionPremises.normalizedIdentityBridge {goal : ExpectedType context}
    (premises : CutFusionPremises scope geometry host body.normalizeAnnotations goal)
    {written : Expr .formation count scope.dimensionCount}
    {path : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls (UniverseReduction.normalize written) ⟨goal, path⟩)
    {checked : SurfaceAt scope goal.form}
    (bare : Derives host (stagedCuts scope decls geometry body).normalizeAnnotations (.ofDecorated checked.term))
    (identity : host.lexical.conversions.query checked.term.read.formation goal.form =
      some (FibrantIso.identity goal.type)) :
    IdentityFusionRoot host (stagedCuts scope decls geometry body).normalizeAnnotations
      (CutSource.ascribeBuilt written (fusedCut scope decls geometry body)).normalizeAnnotations :=
  .bridge (normalizeIdentityAscription formed bare identity) (premises.normalizedType formed)

end Fusion

/-- Order information after normalization is obtained from the
new written keys. Exact rechecking of the common operand recovers
a directed join even when the old orientation has reversed. -/
theorem normalizedAscriptionAlias_join
    {first next : Expr .formation count scope.dimensionCount} {body : CutSource scope decls}
    {leftRead rightRead : SurfaceReading scope}
    (left : Derives host (CutSource.ascribeBuilt first body).normalizeAnnotations leftRead)
    (right : Derives host (CutSource.ascribeBuilt next body).normalizeAnnotations rightRead)
    (same : leftRead.inferredMember = rightRead.inferredMember) :
    ReductionJoin (ContextStep (canonicalSourceWithFusionBridge host))
      (CutSource.ascribeBuilt first body).normalizeAnnotations (CutSource.ascribeBuilt next body).normalizeAnnotations := by
  let base := withIdentityAscriptions (withEndpointRepair host) host
  have joined := accepted_ascriptions_join base writtenFormationRank left right same writtenFormationRank_inj
  exact joined.map id (fun move => move.weakenRoots (nextRule := canonicalSourceWithFusionBridge host) (fun root => .inl (.inl root)))

/-- Alias orientation can be chosen at the normalized key from the
start. Ascription roots with this ranking never reverse under
annotation normalization, when the normalized checks still agree. -/
def normalizedFormationRank : FormationRank :=
  fun written => writtenFormationRank (UniverseReduction.normalize written)

theorem AscriptionAliasRoot.normalize_forward
    {before after : CutSource scope decls} (original : AscriptionAliasRoot host normalizedFormationRank before after)
    {leftRead rightRead : SurfaceReading scope}
    (left : Derives host before.normalizeAnnotations leftRead)
    (right : Derives host after.normalizeAnnotations rightRead)
    (same : leftRead.inferredMember = rightRead.inferredMember) :
    AscriptionAliasRoot host normalizedFormationRank before.normalizeAnnotations after.normalizeAnnotations := by
  cases original with
  | changeType _ _ _ _ smaller =>
    cases left with
    | ascribeBuilt leftType bodyAt chosen =>
      rename_i oldReading expected checked
      cases right with
      | ascribeBuilt rightType nextBody nextChosen =>
        rename_i newReading nextReading secondChecked
        rcases oldReading with ⟨oldGoal, oldPath⟩
        rcases newReading with ⟨newGoal, newPath⟩
        let literal := fun (read : InferredMember context) => (⟨read.type, read.formation⟩ : ExpectedType context)
        have goals : oldGoal = newGoal :=
          (congrArg literal ((SurfaceAt.literalReading checked).symm.trans
            (same.trans (SurfaceAt.literalReading secondChecked))))
        subst newGoal
        refine .changeType leftType rightType bodyAt chosen ?_
        simpa only [normalizedFormationRank, UniverseReduction.normalize_idempotent] using smaller

private theorem strict_path_cannot_return {Item : Type u} {step : Item → Item → Prop}
    (terminates : WellFounded (fun next first => step first next))
    {first next : Item} (back : step next first) : ¬ ReductionPath step first next := by
  intro path
  have reversed {start stop : Item} (moves : ReductionPath step start stop) :
      Relation.TransGen (fun next first => step first next) stop start ∨ stop = start := by
    induction moves with
    | refl => exact .inr rfl
    | more edge _ rest =>
      rcases rest with later | rfl
      · exact .inl (.tail later edge)
      · exact .inl (.single edge)
  have cycle : Relation.TransGen (fun next first => step first next) first first := by
    rcases reversed path with moves | rfl
    · exact (show Relation.TransGen (fun next first => step first next) first next from .single back).trans moves
    · exact .single back
  have acyclic {item : Item} (accepted : Acc (Relation.TransGen (fun next first => step first next)) item) :
      ¬ Relation.TransGen (fun next first => step first next) item item := by
    induction accepted with
    | intro node _ ih => exact fun edge => ih node edge edge
  exact acyclic (terminates.transGen.apply first) cycle

/-- A known accepted reverse alias is sufficient to refute forward
simulation, even by multiple steps in the full compatible mixed
relation. Its reverse edge also gives a literal directed join. -/
theorem alias_reverse_blocks_forward {first next : CutSource scope decls}
    (reversed : AscriptionAliasRoot host writtenFormationRank next first) :
    ¬ ContextSteps (mixedSourceRules (canonicalSourceWithFusionBridge host)) first next :=
  strict_path_cannot_return (fullMixedSource_stronglyNormalizing host)
    (show ContextStep (mixedSourceRules (canonicalSourceWithFusionBridge host)) next first from
      .root (.inl (.inl (.inl (.inr reversed)))))

namespace NormalizedAliasExample

open PresheafNat (terminal naturals discreteMotive)
open PathConfluenceObstruction (eqIso registry)

private abbrev closed := Telescope.empty terminal
private abbrev declarations := VariableDeclarations.default closed

private def finiteType (context : Presheaf.{0}) : Small context :=
  (discreteMotive (fun _ => Fin 2)).reindex (⟨fun _ => (0 : Nat), fun _ _ => rfl⟩ : Map context naturals)

private def code (context : Presheaf.{0}) : Reading context :=
  Reading.fromCode (finiteType context).classify

private def goal (context : Presheaf.{0}) : Lexical.TypeReading context :=
  decoded (code context)

private theorem native {context : Presheaf.{0}} : finiteType context = (goal context).expected.type :=
  (Russell.decodeFibrant_classify (finiteType context)).symm

private def baseMember (context : Presheaf.{0}) : Section (finiteType context) :=
  ⟨⟨fun site => ⟨site, (1 : Fin 2)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def literal (scope : Telescope context count) : SurfaceReading scope :=
  .ofDecorated (.given (goal context).expected.form (convert (eqIso native) (baseMember context)))

private noncomputable def fixture : Host where
  lexical :=
    { conversions := registry
      typeName {context} {_} _ _ := some (goal context).expected
      termName scope _ := some (literal scope)
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name {context} {_} _ _ := some (finiteType context).classify
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private abbrev low : Expr .formation 0 closed.dimensionCount := .decode (.name 0)
private abbrev high : Expr .formation 0 closed.dimensionCount := .decode (.quote low)
private abbrev alias : Expr .formation 0 closed.dimensionCount := .name 2
private abbrev operand : CutSource closed declarations := .name 7
private abbrev old : CutSource closed declarations := .ascribeBuilt high operand
private abbrev new : CutSource closed declarations := .ascribeBuilt alias operand

private theorem readsLow : Forms fixture closed declarations low (goal terminal) :=
  .decode (.codeName rfl)

private theorem readsHigh : Forms fixture closed declarations high (goal terminal) := by
  have readsNormalized : Forms fixture closed declarations (UniverseReduction.normalize high) (goal terminal) := readsLow
  have equality := primitive_quoteDecode_infer fixture declarations (.name 0)
  apply (infer_iff fixture closed declarations high (goal terminal)).mp
  rw [infer.eq_8 fixture closed declarations (.quote low), equality]
  exact (infer.eq_8 fixture closed declarations (.name 0)).symm.trans readsNormalized.accepts

private theorem readsAlias : Forms fixture closed declarations alias (goal terminal) :=
  .typeName rfl

private theorem converts :
    ∃ checked : SurfaceAt closed (goal terminal).expected.form,
      (literal closed).coerce fixture.lexical.conversions (goal terminal).expected.form = some checked := by
  let chosen := FibrantIso.identity (goal terminal).expected.type
  refine ⟨⟨_, .convert (goal terminal).expected.form chosen (literal closed).term, rfl⟩, ?_⟩
  apply ((literal closed).coerce_exact fixture.lexical.conversions (goal terminal).expected.form _).mpr
  refine ⟨chosen, ?_, rfl⟩
  classical
  change (if equal : (goal terminal).expected.type = (goal terminal).expected.type then some (eqIso equal) else none) = some chosen
  exact dite_eq_left rfl

/-- A genuine accepted alias edge reverses after written
normalization. The two normalized terms read identically and join
by the newly oriented checked alias, but the original direction is
impossible even through intermediate mixed-reduction terms. -/
theorem accepted_rank_reversal :
    AscriptionAliasRoot fixture writtenFormationRank old new ∧
      AscriptionAliasRoot fixture writtenFormationRank new.normalizeAnnotations old.normalizeAnnotations ∧
      observe fixture old.normalizeAnnotations = observe fixture new.normalizeAnnotations ∧
      ¬ ContextSteps (mixedSourceRules (canonicalSourceWithFusionBridge fixture))
        old.normalizeAnnotations new.normalizeAnnotations := by
  obtain ⟨checked, selection⟩ := converts
  have bodyAt : Derives fixture operand (literal closed) := .name rfl
  have original : AscriptionAliasRoot fixture writtenFormationRank old new :=
    .changeType readsHigh readsAlias bodyAt selection (by decide)
  have reverse : AscriptionAliasRoot fixture writtenFormationRank new.normalizeAnnotations old.normalizeAnnotations :=
    .changeType readsAlias readsLow bodyAt selection (by decide)
  refine ⟨original, reverse, ?_, alias_reverse_blocks_forward reverse⟩
  obtain ⟨calculation⟩ := reverse.exact
  exact (ContextualEquality.principal calculation).observe_eq.symm

/-- The obstruction is to universal directed projection, even
though these particular normalized residuals are exactly accepted. -/
theorem universal_forward_simulation_fails :
    ¬ CoreAnnotationSimulation (canonicalSourceWithFusionBridge fixture) := by
  obtain ⟨original, _, _, blocked⟩ := accepted_rank_reversal
  exact fun simulate => blocked (simulate (.root (.inl (.inl (.inr original)))))

end NormalizedAliasExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
