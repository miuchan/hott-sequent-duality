import CubicalCodeExposurePrincipalOrigin
import CubicalNormalizedContextualCutReplay
import CubicalLexicalDirectCheckedAnnotations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open NativeCutProof (CompiledReadingConversion ExactMixedReadingReplay ofReading)
open RankedOriginCompletion (WrittenSystem SignedReplay NativeJoin emitted legacyCompiled_mixedJoin WrittenConversion)
open SimpleFunctions (ReductionPath ReductionJoin)
open OriginCompletion (compileState canonicalCompiler)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

/-- A primitive universe-code name or observation uses the literal
decoder, retaining no different checking presentation. -/
private theorem primitiveCode_is_literal {written : Expr .code n s.dimensionCount} {code : Reading c}
    (primitive : PrimitiveCode written) (selected : Forms host s decls written code) :
    ∃ map, code = Reading.fromCode map := by
  cases primitive with
  | name label => cases selected; exact ⟨_,rfl⟩
  | observe term meaning => cases selected; exact ⟨_,rfl⟩

private theorem erase_exactIdentity {read : SurfaceReading s} (fixed : read.formation.unital = read.formation) :
    CompiledReadingConversion (unitalReading read) read := by
  have form : read.term.read.allowCuts.formation = read.formation :=
    eq_of_heq (InferredMember.mk.inj (NativeCutProof.ofReading_inferred_exact read)).2.2
  have move : NativeCutProof.IdentityErasure (ofReading (unitalReading read)) (ofReading read) := by
    change NativeCutProof.IdentityErasure
      ⟨_,_,.convert read.formation.unital (FibrantIso.identity read.type) read.term.read.allowCuts⟩
      ⟨_,_,read.term.read.allowCuts⟩
    rw [fixed,← form]
    exact .erase read.term.read.allowCuts
  exact .single (.inl (NativeCutProof.withIdentityErasure_iff_compatible.mp (.inr move.contextual)))

private theorem selectedIdentity {type : Small c} {form : Derivation c type}
    (selected : SurfaceAt s form) :
    CompiledReadingConversion (.ofDecorated (.convert form (FibrantIso.identity type) selected.term))
      (.ofDecorated selected.term) := by
  have exactForm : selected.term.read.allowCuts.formation = form :=
    (eq_of_heq (InferredMember.mk.inj
      (NativeCutProof.ofReading_inferred_exact (.ofDecorated selected.term))).2.2).trans selected.formation
  let goal (nextForm : Derivation c type) : Prop :=
    NativeCutProof.IdentityErasure
      (⟨_,_,.convert nextForm (FibrantIso.identity type) selected.term.read.allowCuts⟩ : NativeCutProof s)
      ⟨_,_,selected.term.read.allowCuts⟩
  have identity : goal form :=
    Eq.mp (congrArg goal exactForm) (NativeCutProof.IdentityErasure.erase selected.term.read.allowCuts)
  exact .single (.inl (NativeCutProof.withIdentityErasure_iff_compatible.mp (.inr identity.contextual)))

private theorem literalDecoder_identity (map : Map c russellUniverse.{0})
    (selected : SurfaceAt s (Reading.fromCode map).formed.expected.form) :
    CompiledReadingConversion (.ofDecorated ((Reading.fromCode map).atDecodedFormation selected).term)
      (.ofDecorated selected.term) :=
  selectedIdentity selected

/-- Move the actual primitive decoder from a type annotation into
the code-annotation form. Both lexical checks select the same
typed body, including when the input is rejected. -/
theorem eliminateUnital_foldPrimitiveCode {code : Expr .code n s.dimensionCount}
    (primitive : PrimitiveCode code) (term : LexicalTerm n s.dimensionCount) :
    ReadingOptionReplay
      (eliminateUnital host (.ascribe (.decode code) term : CutSource s decls))
      (eliminateUnital host (.ascribeCode code term : CutSource s decls)) := by
  change ReadingOptionReplay (eliminateWith host unitalReading (.ascribe (.decode code) term : CutSource s decls))
    (eliminateWith host unitalReading (.ascribeCode code term))
  simp only [eliminateWith]
  unfold checkAscription checkDecoded
  rw [infer]
  cases accepted : infer host s decls code with
  | none => exact .none
  | some reading =>
    obtain ⟨map,rfl⟩ := primitiveCode_is_literal primitive ((infer_iff _ _ _ _ _).mp accepted)
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    have same : decoded (Reading.fromCode map) = (Reading.fromCode map).formed := rfl
    rw [same]
    cases actual : Lexical.checkWithDeclarations host.lexical s decls term (Reading.fromCode map).formed with
    | none => exact .none
    | some ready =>
      simp only [Option.bind_some, Option.pure_def, Option.map_some]
      have moves : CompiledReadingConversion (.ofDecorated ready.term)
          (.ofDecorated ((Reading.fromCode map).atDecodedFormation ready).term) :=
        (literalDecoder_identity map ready).reverse
      exact .some ((show ExactMixedReadingReplay _ _ from
        ⟨moves.preserves_inferred,legacyCompiled_mixedJoin moves⟩).presentUnital)

/-- The written contraction acts on an actual primitive lexical
ascription. The annotation measure decreases by one decoder. -/
inductive PrimitiveDecoderFold : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {decls : VariableDeclarations s} → CutSource s decls → CutSource s decls → Prop
  | fold {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {code : Expr .code n s.dimensionCount} (primitive : PrimitiveCode code)
      (term : LexicalTerm n s.dimensionCount) :
      PrimitiveDecoderFold (decls := decls) (.ascribe (.decode code) term) (.ascribeCode code term)

def primitiveDecoderFoldRules : RootRelation := ⟨PrimitiveDecoderFold⟩

theorem primitiveDecoderFold_replays_normalized (host : Host) : NormalizedRootReplay host primitiveDecoderFoldRules := by
  intro c n s decls first next moved
  cases (show PrimitiveDecoderFold first next from moved) with
  | fold primitive term => exact eliminateUnital_foldPrimitiveCode primitive term

/-- The rule rechecks in every actual normalized term position,
including a dependent wall or an enclosing typed substitution. -/
theorem ContextStep.foldPrimitiveCode_rechecks {first next : CutSource s decls}
    (step : ContextStep primitiveDecoderFoldRules first next) :
    ReadingOptionReplay (eliminateUnital host first) (eliminateUnital host next) :=
  step.replay_normalized (primitiveDecoderFold_replays_normalized host)

/-- A prepared built ascription is an erasable identity precisely
in the certified case where its selected literal form is already the
body's form and the actual registry offers the identity conversion. -/
theorem eliminateUnital_identityBuilt {written : Expr .formation n s.dimensionCount}
    {body : CutSource s decls} {goal : Lexical.TypeReading c}
    {selected : SurfaceAt s goal.expected.form}
    (formed : Forms host s decls written goal)
    (accepted : eliminateUnital host body = some (.ofDecorated selected.term))
    (offered : host.lexical.conversions.query selected.term.read.formation goal.expected.form =
      some (FibrantIso.identity goal.expected.type)) :
    ReadingOptionReplay (eliminateUnital host (.ascribeBuilt written body)) (eliminateUnital host body) := by
  let wrapped : SurfaceAt s goal.expected.form :=
    ⟨_,.convert goal.expected.form (FibrantIso.identity _) selected.term,rfl⟩
  let original : SurfaceReading s := .ofDecorated selected.term
  let raw : SurfaceReading s := .ofDecorated wrapped.term
  have chose : original.coerce host.lexical.conversions goal.expected.form = some wrapped :=
    (original.coerce_exact _ _ wrapped).mpr ⟨_,offered,rfl⟩
  have fixed : raw.formation.unital = raw.formation := by
    change goal.expected.form.unital = goal.expected.form
    have formation := (eliminateUnital_formation_fixed accepted)
    change selected.term.read.formation.unital = selected.term.read.formation at formation
    exact (congrArg Derivation.unital selected.formation).symm.trans (formation.trans selected.formation)
  have before : eliminateUnital host (.ascribeBuilt written body) = some (unitalReading raw) := by
    change eliminateWith host unitalReading (.ascribeBuilt written body) = _
    simp only [eliminateWith]
    change ((do
      let form ← infer host s decls written
      let read ← eliminateUnital host body
      let chosen ← read.coerce host.lexical.conversions form.expected.form
      return SurfaceReading.ofDecorated chosen.term) : Option _).map unitalReading = _
    rw [formed.accepts,accepted]
    simp only [Option.bind_eq_bind, Option.bind_some]
    change ((original.coerce host.lexical.conversions goal.expected.form).bind
      (fun chosen => some (SurfaceReading.ofDecorated chosen.term))).map unitalReading = _
    rw [chose]
    rfl
  have result : CompiledReadingConversion (unitalReading raw) original :=
    (erase_exactIdentity fixed).trans (selectedIdentity selected)
  exact ReadingOptionReplay.of_checkedJoin before accepted (legacyCompiled_mixedJoin result)

private theorem primitiveFold_rank_data {first next : CutSource s decls}
    (move : ContextStep primitiveDecoderFoldRules first next) :
    next.reductionWeight = first.reductionWeight ∧ next.quoteShapeCost = first.quoteShapeCost ∧
      next.annotationWeight < first.annotationWeight := by
  induction move with
  | root actual =>
    cases (show PrimitiveDecoderFold _ _ from actual)
    refine ⟨rfl,rfl,?_⟩
    exact Nat.lt_succ_self _
  | @composeWall _ _ _ _ _ family cap guards before after focus _ others ih =>
    have weights : (fun i => (after i).reductionWeight) = fun i => (before i).reductionWeight := by
      funext i
      by_cases chosen : i = focus
      · subst i
        exact ih.1
      · exact congrArg reductionWeight (others i chosen).symm
    have shapes : (fun i => (after i).quoteShapeCost) = fun i => (before i).quoteShapeCost := by
      funext i
      by_cases chosen : i = focus
      · subst i
        exact ih.2.1
      · exact congrArg quoteShapeCost (others i chosen).symm
    have smaller := wallWeight_lt_at focus ih.2.2 (fun i different => congrArg annotationWeight (others i different))
    exact ⟨by simp only [reductionWeight,weights],by simp only [quoteShapeCost,shapes],
      by simp only [annotationWeight]; omega⟩
  | _ =>
    obtain ⟨weight,shape,smaller⟩ := ‹_ ∧ _ ∧ _›
    simp only [reductionWeight,quoteShapeCost,annotationWeight,weight,shape,true_and]
    omega

theorem primitiveDecoderFold_rank_lt {first next : ScriptClass s decls}
    (move : QuotientScriptStep primitiveDecoderFoldRules first next) :
    Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt (checkedCodeExposureRank next) (checkedCodeExposureRank first) := by
  obtain ⟨first,next,actual,rfl,rfl⟩ := move
  obtain ⟨weight,shape,smaller⟩ := primitiveFold_rank_data actual
  exact Prod.lex_def.mpr (.inr ⟨Prod.ext weight shape,smaller⟩)

namespace CodeExposurePrincipalOrigin

/-- Preparing all annotations and exposing built code leaves preserves
the primitive decoder fold in every written context. -/
theorem primitiveFold_presents {first next : CutSource s decls}
    (move : ContextStep primitiveDecoderFoldRules first next) :
    ContextStep primitiveDecoderFoldRules (presented first) (presented next) := by
  induction move with
  | root chosen =>
    cases (show PrimitiveDecoderFold _ _ from chosen) with
    | fold primitive term =>
      cases primitive with
      | name i => exact .root (.fold (.name i) term)
      | observe text meaning => exact .root (.fold (.observe text meaning) term)
  | ascribeBuilt form _ ih => exact .ascribeBuilt (UniverseReduction.normalize form) ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuilt (UniverseReduction.normalize (.decode code)) ih
  | cut change _ ih => exact .cut change ih
  | lambda head _ ih => exact .lambda head ih
  | applyFn argument _ ih => exact .applyFn (presented argument) ih
  | applyArg fn _ ih => exact .applyArg (presented fn) ih
  | pairLeft head tail rhs _ ih => exact .pairLeft head tail (presented rhs) ih
  | pairRight head tail lhs _ ih => exact .pairRight head tail (presented lhs) ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathLower form upper body _ ih =>
    exact .pathLower (UniverseReduction.normalize form) (presented upper) (presented body) ih
  | pathUpper form lower body _ ih =>
    exact .pathUpper (UniverseReduction.normalize form) (presented lower) (presented body) ih
  | pathBody form lower upper _ ih =>
    exact .pathBody (UniverseReduction.normalize form) (presented lower) (presented upper) ih
  | pathApply pos _ ih => exact .pathApply pos ih
  | glueBase form part _ ih => exact .glueBase form (presented part) ih
  | gluePart form base _ ih => exact .gluePart form (presented base) ih
  | unglue _ ih => exact .unglue ih
  | composeCap form guards walls _ ih =>
    exact .composeCap (UniverseReduction.normalize form) guards (fun i => presented (walls i)) ih
  | composeWall form cap guards index _ unchanged ih =>
    exact .composeWall (UniverseReduction.normalize form) (presented cap) guards index ih
      (fun i different => congrArg presented (unchanged i different))

private theorem canonical_fixed (before : CutSource s decls)
    (fixed : canonicalUnitalClass (scriptClass (presented before)) = scriptClass (presented before)) :
    eliminateCanonicalExposure host (scriptClass before) = eliminateUnital host (presented before) := by
  rw [compiler_presents,canonicalCompiler,fixed]
  rfl

private theorem canonical_cutFree (before : CutSource s decls) (free : before.SourceCutFree) :
    eliminateCanonicalExposure host (scriptClass before) = eliminateUnital host (presented before) :=
  canonical_fixed before ((presented_cutFree before).mpr free).canonicalUnital_eq

/-- Preserve the old principal graph and add two source families:
primitive lexical decoder folds and the old typed identity
ascriptions, with their exact canonical compiler replay. -/
def RussellStep (host : Host) (first next : ScriptClass s decls) : Prop :=
  (QuotientScriptStep primitiveDecoderFoldRules first next ∨ QuotientScriptStep (identityAscriptionRules host) first next) ∧
    ReadingOptionReplay (eliminateCanonicalExposure host first) (eliminateCanonicalExposure host next)

def russellSystem (host : Host) : WrittenSystem s decls ((Nat × Nat) × Nat) where
  moves first next := (system host).moves first next ∨ RussellStep host first next
  rank := checkedCodeExposureRank
  decreases := by
    intro first next move
    rcases move with old | ⟨(primitive | typed),_⟩
    · exact (system host).decreases old
    · exact primitiveDecoderFold_rank_lt primitive
    · obtain ⟨first,next,actual,rfl,rfl⟩ := typed
      exact .left _ _ (.left _ _ (actual.decreases (identityAscriptionRules_decreases host)))

theorem russell_signedReplay (host : Host) :
    SignedReplay (russellSystem (s := s) (decls := decls) host) (eliminateCanonicalExposure host) := by
  intro first next read direction checked
  rcases direction with (prior | ⟨law,native⟩) | (prior | ⟨law,native⟩)
  · exact signedReplay host (.inl prior) checked
  · obtain ⟨found,readback,_,joined⟩ := native.recheck checked
    exact ⟨found,readback,joined⟩
  · exact signedReplay host (.inr prior) checked
  · obtain ⟨found,readback,_,joined⟩ := native.symm.recheck checked
    exact ⟨found,readback,joined⟩

/-- On an arbitrary written origin it suffices to track the fold
between its two actual canonical script classes. All enclosing
normalized contexts use the same native replay theorem. -/
theorem primitiveDecoderFold_of_canonical {first next : ScriptClass s decls}
    (original : QuotientScriptStep primitiveDecoderFoldRules first next)
    (prepared : QuotientScriptStep primitiveDecoderFoldRules
      (canonicalUnitalAnnotationClass (exposeCodeClass first))
      (canonicalUnitalAnnotationClass (exposeCodeClass next))) :
    RussellStep host first next :=
  ⟨.inl original, QuotientScriptStep.replay_normalized prepared (primitiveDecoderFold_replays_normalized host)⟩

/-- Lexical decoder folds are supported in arbitrary cut-free
written contexts, including beneath built code presentations. -/
theorem primitiveDecoderFold {first next : CutSource s decls}
    (actual : ContextStep primitiveDecoderFoldRules first next)
    (firstFree : first.SourceCutFree) (nextFree : next.SourceCutFree) :
    RussellStep host (scriptClass first) (scriptClass next) := by
  refine ⟨.inl ⟨first,next,actual,rfl,rfl⟩,?_⟩
  rw [canonical_cutFree first firstFree,canonical_cutFree next nextFree]
  exact (primitiveFold_presents actual).foldPrimitiveCode_rechecks

/-- Reindex the primitive decoder judgement along a genuine single
cut between different telescope widths. The canonical compiler keeps
that cut and the native recheck follows its actual geometric map. -/
theorem primitiveDecoderFold_underCut {ctx : Lexical.SubstitutionContext}
    {first next : CutSource ctx.source ctx.sourceDecls}
    (actual : ContextStep primitiveDecoderFoldRules first next)
    (firstFree : first.SourceCutFree) (nextFree : next.SourceCutFree)
    (nonunit : ¬ (ctx.n = ctx.m ∧ ctx.source.dimensionCount = ctx.target.dimensionCount)) :
    RussellStep host (scriptClass (.cut ctx first)) (scriptClass (.cut ctx next)) := by
  have firstFixed : canonicalUnitalClass (scriptClass (presented (.cut ctx first))) =
      scriptClass (presented (.cut ctx first)) :=
    canonicalUnital_single_nondegenerate_cut ((presented_cutFree first).mpr firstFree) nonunit
  have nextFixed : canonicalUnitalClass (scriptClass (presented (.cut ctx next))) =
      scriptClass (presented (.cut ctx next)) :=
    canonicalUnital_single_nondegenerate_cut ((presented_cutFree next).mpr nextFree) nonunit
  refine ⟨.inl ⟨_,_,.cut ctx actual,rfl,rfl⟩,?_⟩
  rw [canonical_fixed _ firstFixed,canonical_fixed _ nextFixed]
  exact (primitiveFold_presents (.cut ctx actual)).foldPrimitiveCode_rechecks

/-- The old checked code-ascription erasure joins in the full graph
when its decoded presentation rechecks the same exact section by
identity after preparing the source. -/
theorem identityCode {written : Expr .code n s.dimensionCount}
    {body : CutSource s decls} {goal : Lexical.TypeReading c} {selected : SurfaceAt s goal.expected.form}
    (old : IdentityCodeAscriptionRoot host (.ascribeBuiltCode written body) body)
    (formed : Forms host s decls (UniverseReduction.normalize (.decode written)) goal)
    (accepted : eliminateUnital host (presented body) = some (.ofDecorated selected.term))
    (offered : host.lexical.conversions.query selected.term.read.formation goal.expected.form =
      some (FibrantIso.identity goal.expected.type)) (free : body.SourceCutFree) :
    RussellStep host (scriptClass (.ascribeBuiltCode written body)) (scriptClass body) := by
  let first : CutSource s decls := .ascribeBuiltCode written body
  refine ⟨.inr ⟨first,body,.root (.inr old),rfl,rfl⟩,?_⟩
  rw [canonical_cutFree first free,canonical_cutFree body free]
  exact eliminateUnital_identityBuilt formed accepted offered

/-- The same check covers legacy type identity erasure once the
prepared annotation has selected its own unchanged operand. -/
theorem identityType {written : Expr .formation n s.dimensionCount}
    {body : CutSource s decls} {goal : Lexical.TypeReading c} {selected : SurfaceAt s goal.expected.form}
    (old : IdentityAscriptionRoot host (.ascribeBuilt written body) body)
    (formed : Forms host s decls (UniverseReduction.normalize written) goal)
    (accepted : eliminateUnital host (presented body) = some (.ofDecorated selected.term))
    (offered : host.lexical.conversions.query selected.term.read.formation goal.expected.form =
      some (FibrantIso.identity goal.expected.type)) (free : body.SourceCutFree) :
    RussellStep host (scriptClass (.ascribeBuilt written body)) (scriptClass body) := by
  let first : CutSource s decls := .ascribeBuilt written body
  refine ⟨.inr ⟨first,body,.root (.inl old),rfl,rfl⟩,?_⟩
  rw [canonical_cutFree first free,canonical_cutFree body free]
  exact eliminateUnital_identityBuilt formed accepted offered

theorem russell_emissions_join_iff_written {first next : CutSource s decls} {left right : SurfaceReading s}
    (before : eliminateCanonicalExposure host (scriptClass first) = some left)
    (after : eliminateCanonicalExposure host (scriptClass next) = some right) :
    ReductionJoin RankedOriginCompletion.Step
      (RankedOriginCompletion.complete (russellSystem host) (compileState before))
      (RankedOriginCompletion.complete (russellSystem host) (compileState after)) ↔
      WrittenConversion (russellSystem host) (scriptClass first) (scriptClass next) :=
  RankedOriginCompletion.join_iff_written (russell_signedReplay host)

end CodeExposurePrincipalOrigin

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
