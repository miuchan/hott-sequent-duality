import CubicalNativeWrittenHeadReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open CutBoundary (PrincipalComputation PathPremises KanPremises KanOperands pathResult_reading)
open NativeCutProof (CompiledReadingConversion)
open SimpleFunctions (ReductionPath ReductionJoin)
open DependentPaths (Ambient endpointSite)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

private def decoratedCoercion (registry : Conversions) (expected : ExpectedType c) (read : SurfaceReading s) :
    Option (SurfaceReading s) :=
  (read.coerce registry expected.form).map (fun selected => .ofDecorated selected.term)

private theorem decorated_inferredExpected {A : Small c} {formation : Derivation c A} (chosen : SurfaceAt s formation) :
    inferredExpected (SurfaceReading.ofDecorated chosen.term).inferredMember = ⟨A, formation⟩ := by
  rw [SurfaceReading.ofDecorated_inferredMember, SurfaceAt.literalReading]
  rfl

/-- A checked change to a built type annotation with the exact same
inferred judgement preserves the literal compiler output. The body
and both arguments of its registry query agree, so the same actual
fibrant isomorphism is retained. -/
theorem builtTypeAnnotation_sameCompilation {first next : Expr .formation n s.dimensionCount}
    {body : CutSource s decls} {left right : SurfaceReading s}
    (before : Derives host (.ascribeBuilt first body) left)
    (after : Derives host (.ascribeBuilt next body) right)
    (agrees : left.inferredMember = right.inferredMember) : left = right := by
  cases before with
  | ascribeBuilt oldAt oldBody oldQuery =>
    rename_i oldForm oldRead oldSelected
    cases after with
    | ascribeBuilt newAt newBody newQuery =>
      rename_i newForm newRead newSelected
      have sameGoal : oldForm.expected = newForm.expected :=
        (decorated_inferredExpected oldSelected).symm.trans
          ((congrArg inferredExpected agrees).trans (decorated_inferredExpected newSelected))
      have sameBody := sameReading oldBody newBody
      have leftCheck : decoratedCoercion host.lexical.conversions oldForm.expected oldRead =
          some (.ofDecorated oldSelected.term) := by
        unfold decoratedCoercion
        rw [oldQuery]
        rfl
      have rightCheck : decoratedCoercion host.lexical.conversions newForm.expected newRead =
          some (.ofDecorated newSelected.term) := by
        unfold decoratedCoercion
        rw [newQuery]
        rfl
      have common : decoratedCoercion host.lexical.conversions oldForm.expected oldRead =
          decoratedCoercion host.lexical.conversions newForm.expected newRead := by
        rw [sameGoal, sameBody]
      exact Option.some.inj (leftCheck.symm.trans (common.trans rightCheck))

private def formationOrigin : {ctx : Presheaf.{0}} → {A : Small ctx} → Derivation ctx A →
    Option ((scope : Presheaf.{0}) × ExpectedType scope)
  | _, _, .path source _ => some ⟨_, ⟨_, source⟩⟩
  | _, _, .pull source _ => some ⟨_, ⟨_, source⟩⟩
  | _, _, _ => none

private theorem path_origin {family : Ambient c} {form : Derivation _ family}
    {low high : SurfaceReading s} {body : SurfaceReading s.dimension}
    (checked : PathPremises host.lexical form low high body) :
    formationOrigin checked.result.inferredMember.formation =
      some ⟨Russell.UATransport.intervalProduct c, ⟨family, form⟩⟩ := by
  unfold PathPremises.result
  rw [pathResult_reading]
  rfl

private theorem kan_origin {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)}
    {cap : SurfaceReading s} {box : KanOperands s} (checked : KanPremises host.lexical ambient cap box) :
    formationOrigin checked.result.inferredMember.formation =
      some ⟨Russell.UATransport.intervalProduct c, ambient.expected⟩ := by
  rw [checked.result_reading]
  rfl

private theorem same_path_premises_output {family : Ambient c} {form : Derivation _ family}
    {low high : SurfaceReading s} {body : SurfaceReading s.dimension}
    (first next : PathPremises host.lexical form low high body) : first.result = next.result := by
  cases first with
  | mk lo hi line loAt hiAt lineAt test offered fit =>
    cases next with
    | mk nextLo nextHi nextLine nextLoAt nextHiAt nextLineAt nextTest nextOffered nextFit =>
      have loEq := Option.some.inj (loAt.symm.trans nextLoAt)
      have hiEq := Option.some.inj (hiAt.symm.trans nextHiAt)
      have lineEq := Option.some.inj (lineAt.symm.trans nextLineAt)
      subst nextLo
      subst nextHi
      subst nextLine
      rfl

/-- The declared path compiler places the actual selected line
formation in the result. If it is unchanged, both endpoints and the
line are rechecked with the same literal registry responses. -/
theorem pathFamilyAnnotation_sameCompilation
    {first next : Expr .formation n (s.dimensionCount + 1)} {low high : CutSource s decls}
    {body : CutSource s.dimension decls.dimensionExtension} {left right : SurfaceReading s}
    (before : Derives host (.pathAt first low high body) left)
    (after : Derives host (.pathAt next low high body) right)
    (agrees : left.inferredMember = right.inferredMember) : left = right := by
  cases before with
  | pathAt familyAt lowAt highAt bodyAt selected =>
    rename_i original lowRead highRead bodyRead
    cases after with
    | pathAt newFamilyAt newLowAt newHighAt newBodyAt newSelected =>
      rename_i updated newLowRead newHighRead newBodyRead
      have chosen : original.expected = updated.expected := by
        have origins := (path_origin selected).symm.trans
          ((congrArg (fun read => formationOrigin read.formation) agrees).trans (path_origin newSelected))
        exact eq_of_heq (Sigma.mk.inj (Option.some.inj origins)).2
      cases original with
      | mk oldExpected oldMetadata =>
        cases updated with
        | mk newExpected newMetadata =>
          change oldExpected = newExpected at chosen
          subst newExpected
          have sameLow := sameReading lowAt newLowAt
          have sameHigh := sameReading highAt newHighAt
          have sameLine := sameReading bodyAt newBodyAt
          subst newLowRead
          subst newHighRead
          subst newBodyRead
          exact same_path_premises_output selected newSelected

private theorem same_kan_premises_output {ambient nextAmbient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)}
    {cap : SurfaceReading s} {box : KanOperands s}
    (first : KanPremises host.lexical ambient cap box) (next : KanPremises host.lexical nextAmbient cap box)
    (sameGoal : ambient.expected = nextAmbient.expected) : first.result = next.result := by
  cases ambient with
  | mk goal metadata =>
    cases nextAmbient with
    | mk nextGoal nextMetadata =>
      change goal = nextGoal at sameGoal
      subst nextGoal
      cases first with
      | mk capBefore wallsBefore capAt wallsAt test offered fits =>
        cases next with
        | mk capAfter wallsAfter nextCapAt nextWallsAt nextTest nextOffered nextFits =>
          have capEq := Option.some.inj (capAt.symm.trans nextCapAt)
          have wallsEq : wallsBefore = wallsAfter := funext fun i => Option.some.inj ((wallsAt i).symm.trans (nextWallsAt i))
          subst capAfter
          subst wallsAfter
          rfl

/-- The selected composition family is recoverable from its literal
upper formation. Equal checked results retain that actual family,
so the shared cap and ordered wall terms get exactly the old checked
conversions. -/
theorem kanFamilyAnnotation_sameCompilation {arity : Nat}
    {first next : Expr .formation n (s.dimensionCount + 1)} {cap : CutSource s decls}
    {guards : Fin arity → WrittenFace s} {walls : ∀ i, WallSource (decls := decls) guards i}
    {left right : SurfaceReading s}
    (before : Derives host (.compose first cap guards walls) left)
    (after : Derives host (.compose next cap guards walls) right)
    (agrees : left.inferredMember = right.inferredMember) : left = right := by
  cases before with
  | compose familyAt capAt wallsAt selected =>
    rename_i original capRead sideReads
    cases after with
    | compose nextFamilyAt nextCapAt nextWallsAt nextSelected =>
      rename_i updated nextCapRead nextSideReads
      have chosen : original.expected = updated.expected := by
        have origins := (kan_origin selected).symm.trans
          ((congrArg (fun read => formationOrigin read.formation) agrees).trans (kan_origin nextSelected))
        exact eq_of_heq (Sigma.mk.inj (Option.some.inj origins)).2
      have sameCap := sameReading capAt nextCapAt
      have sameSides : sideReads = nextSideReads := funext fun i => sameReading (wallsAt i) (nextWallsAt i)
      subst nextCapRead
      subst nextSideReads
      exact same_kan_premises_output selected nextSelected chosen

private theorem replay_checked_root_from_computation {first next : CutSource s decls}
    (admitted : (checkedScriptComputations host).moves first next)
    (actual : PrincipalComputation host first next)
    (native : CompiledReadingConversion actual.before actual.after) :
    CheckedNativeReplay host first next := by
  refine ⟨.root admitted, ?_⟩
  intro reading accepted
  exact ⟨actual.after, actual.targetAt, sameReading actual.sourceAt accepted ▸ native⟩

private theorem replay_checked_root_from_equal_emission {first next : CutSource s decls}
    (admitted : (checkedScriptComputations host).moves first next)
    (actual : PrincipalComputation host first next) (literal : actual.before = actual.after) :
    CheckedNativeReplay host first next := by
  apply replay_checked_root_from_computation admitted actual
  rw [literal]
  exact .refl _

theorem certifiedBuiltTypeAnnotation_replays {first next : Expr .formation n s.dimensionCount}
    {body : CutSource s decls}
    (root : (certifiedAnnotationRules host).moves (.ascribeBuilt first body) (.ascribeBuilt next body)) :
    CheckedNativeReplay host (.ascribeBuilt first body) (.ascribeBuilt next body) := by
  have admitted : (checkedScriptComputations host).moves (.ascribeBuilt first body) (.ascribeBuilt next body) := .inr root
  obtain ⟨_, ⟨actual⟩⟩ := root
  exact replay_checked_root_from_equal_emission admitted actual
    (builtTypeAnnotation_sameCompilation actual.sourceAt actual.targetAt actual.reads)

theorem certifiedPathFamilyAnnotation_replays
    {first next : Expr .formation n (s.dimensionCount + 1)} {lower upper : CutSource s decls}
    {body : CutSource s.dimension decls.dimensionExtension}
    (root : (certifiedAnnotationRules host).moves (.pathAt first lower upper body) (.pathAt next lower upper body)) :
    CheckedNativeReplay host (.pathAt first lower upper body) (.pathAt next lower upper body) := by
  have admitted : (checkedScriptComputations host).moves (.pathAt first lower upper body) (.pathAt next lower upper body) := .inr root
  obtain ⟨_, ⟨actual⟩⟩ := root
  exact replay_checked_root_from_equal_emission admitted actual
    (pathFamilyAnnotation_sameCompilation actual.sourceAt actual.targetAt actual.reads)

theorem certifiedKanFamilyAnnotation_replays {arity : Nat}
    {first next : Expr .formation n (s.dimensionCount + 1)} {cap : CutSource s decls}
    {guards : Fin arity → WrittenFace s} {walls : ∀ i, WallSource (decls := decls) guards i}
    (root : (certifiedAnnotationRules host).moves (.compose first cap guards walls) (.compose next cap guards walls)) :
    CheckedNativeReplay host (.compose first cap guards walls) (.compose next cap guards walls) := by
  have admitted : (checkedScriptComputations host).moves (.compose first cap guards walls) (.compose next cap guards walls) := .inr root
  obtain ⟨_, ⟨actual⟩⟩ := root
  exact replay_checked_root_from_equal_emission admitted actual
    (kanFamilyAnnotation_sameCompilation actual.sourceAt actual.targetAt actual.reads)

private theorem exact_annotation_from_checks {first next : CutSource s decls} {read : SurfaceReading s}
    (annotation : AnnotationRoot first next) (before : Derives host first read) (after : Derives host next read) :
    CheckedNativeReplay host first next :=
  let actual : PrincipalComputation host first next := ⟨read, read, before, after, rfl⟩
  replay_checked_root_from_equal_emission (.inr ⟨annotation, ⟨actual⟩⟩) actual rfl

/-- This lexical annotation case keeps the actual type reading,
including the optional Path metadata used to check lexical bodies. -/
theorem lexicalTypeAnnotation_replays_with_same_reading {first next : Expr .formation n s.dimensionCount}
    (term : LexicalTerm n s.dimensionCount) (change : UniverseReduction.Step first next)
    {formed : Lexical.TypeReading c} (before : Forms host s decls first formed) (after : Forms host s decls next formed)
    {body : SurfaceAt s formed.expected.form} (checked : Lexical.Checks host.lexical s decls term formed body) :
    CheckedNativeReplay (decls := decls) host (.ascribe first term) (.ascribe next term) :=
  exact_annotation_from_checks (.ascribe term change) (.ascribe before checked) (.ascribe after checked)

theorem lexicalCodeAnnotation_replays_with_same_reading {first next : Expr .code n s.dimensionCount}
    (term : LexicalTerm n s.dimensionCount) (change : UniverseReduction.Step first next)
    {formed : Reading c} (before : Forms host s decls first formed) (after : Forms host s decls next formed)
    {body : SurfaceAt s formed.formed.expected.form}
    (checked : Lexical.Checks host.lexical s decls term formed.formed body) :
    CheckedNativeReplay (decls := decls) host (.ascribeCode first term) (.ascribeCode next term) :=
  exact_annotation_from_checks (.ascribeCode term change) (.ascribeCode before checked) (.ascribeCode after checked)

/-- Built code annotations permit different optional lexical metadata
when the selected formed judgement is the same. Quotation then shows
the whole decoded code agrees, and the exact coercion plus decoding
retain the literal compiler proof. -/
theorem builtCodeAnnotation_replays_with_same_presentation {first next : Expr .code n s.dimensionCount}
    (change : UniverseReduction.Step first next) {body : CutSource s decls}
    {original advanced : Reading c} (before : Forms host s decls first original) (after : Forms host s decls next advanced)
    (presentation : original.formed.expected = advanced.formed.expected)
    {bodyRead : SurfaceReading s} (checked : Derives host body bodyRead)
    {chosen : SurfaceAt s original.formed.expected.form}
    (selected : bodyRead.coerce host.lexical.conversions original.formed.expected.form = some chosen) :
    CheckedNativeReplay host (.ascribeBuiltCode first body) (.ascribeBuiltCode next body) := by
  have sameCode : original.code = advanced.code :=
    original.quote_exact.symm.trans
      ((congrArg (fun expected => DependentRussell.quote expected.form) presentation).trans advanced.quote_exact)
  cases original with
  | mk code left decoded =>
    cases advanced with
    | mk newCode right newDecoded =>
      change code = newCode at sameCode
      subst newCode
      cases left with
      | mk expected metadata =>
        cases right with
        | mk nextExpected nextMetadata =>
          change expected = nextExpected at presentation
          subst nextExpected
          exact exact_annotation_from_checks (.ascribeBuiltCode body change)
            (.ascribeBuiltCode before checked selected)
            (.ascribeBuiltCode (formed := ⟨code, ⟨expected, nextMetadata⟩, newDecoded⟩) after checked selected)

private theorem principal_compiled_readings {first next : CutSource s decls} (root : PrincipalRoot host first next) :
    ∃ before after, Derives host first before ∧ Derives host next after ∧ CompiledReadingConversion before after := by
  obtain ⟨original⟩ := root.exact
  obtain ⟨after, checked, replay⟩ := (CheckedNativeReplay.ofWrittenStep (.principal root)).recheck original.sourceAt
  exact ⟨original.before, after, original.sourceAt, checked, replay⟩

private theorem endpointFork_compiled_readings {beta endpoint : CutSource s decls} (fork : CheckedEndpointFork host beta endpoint) :
    ∃ before after, Derives host beta before ∧ Derives host endpoint after ∧ CompiledReadingConversion before after := by
  obtain ⟨sourceLeft, betaRead, originalLeft, betaAt, leftPath⟩ := principal_compiled_readings fork.betaStep
  obtain ⟨sourceRight, endpointRead, originalRight, endpointAt, rightPath⟩ := principal_compiled_readings fork.endpointStep
  have identical := sameReading originalLeft originalRight
  exact ⟨betaRead, endpointRead, betaAt, endpointAt, leftPath.reverse.trans (identical.symm ▸ rightPath)⟩

private theorem endpointRoot_compiled_readings {first next : CutSource s decls} (root : EndpointRepairRoot host first next) :
    ∃ before after, Derives host first before ∧ Derives host next after ∧ CompiledReadingConversion before after := by
  cases root with
  | toEndpoint fork orientation => exact endpointFork_compiled_readings fork
  | toBeta fork orientation =>
    obtain ⟨before, after, betaAt, endpointAt, path⟩ := endpointFork_compiled_readings fork
    exact ⟨after, before, endpointAt, betaAt, path.reverse⟩

private theorem checkedOuterAscription_replays {first next : CutSource s decls} (move : CheckedOuterAscriptionStep host first next) :
    CheckedNativeReplay host first next := by
  cases move with
  | alias root => exact .ofWrittenStep (.alias root)
  | annotation change actual =>
    exact certifiedBuiltTypeAnnotation_replays ⟨.ascribeBuilt _ change, ⟨actual⟩⟩

private theorem outer_ascriptions_recheck {first next : CutSource s decls}
    (moves : ReductionPath (CheckedOuterAscriptionStep host) first next)
    {read : SurfaceReading s} (checked : Derives host first read) :
    ∃ result, Derives host next result ∧ CompiledReadingConversion read result := by
  induction moves generalizing read with
  | refl => exact ⟨_, checked, .refl _⟩
  | more move _ ih =>
    obtain ⟨_, accepted, firstPart⟩ := (checkedOuterAscription_replays move).recheck checked
    obtain ⟨_, result, secondPart⟩ := ih accepted
    exact ⟨_, result, firstPart.trans secondPart⟩

/-- Endpoint repairs, including the actual checked outer-ascription
paths and cut-script recodings, replay as old native conversions
through the common declared Path application. -/
theorem endpointRepairAfterAscription_replaysNatively (host : Host) :
    RootsReplayNatively host (endpointRepairAfterAscriptionRules host) := by
  intro c n s decls first next root
  have admitted : (checkedScriptComputations host).moves first next :=
    .inl (.inl (.inl (.inl (.inl (.inr root)))))
  obtain ⟨_, _, ⟨_, actual, beforeRecoding⟩, outerChanges, afterRecoding⟩ := root
  obtain ⟨_, endpointRead, originalAt, endpointAt, previous⟩ := endpointRoot_compiled_readings actual
  obtain ⟨read, rewrittenAt, adjusted⟩ := outer_ascriptions_recheck outerChanges (beforeRecoding.recheck originalAt)
  exact replay_checked_root_from_computation admitted
    ⟨read, endpointRead, afterRecoding.recheck rewrittenAt, endpointAt,
      adjusted.preserves_inferred.symm.trans previous.preserves_inferred⟩
    (adjusted.reverse.trans previous)

/-- Literal-emission annotation roots are a checked subrelation.
The preceding type, Path and Kan theorems supply this certificate
from equality of the original inferred judgements. -/
def literalAnnotationRules (host : Host) : RootRelation :=
  ⟨fun first next => AnnotationRoot first next ∧ ∃ read, Derives host first read ∧ Derives host next read⟩

theorem literalAnnotationRules_replayNatively (host : Host) : RootsReplayNatively host (literalAnnotationRules host) := by
  intro c n s decls first next move
  obtain ⟨annotation, _, before, after⟩ := move
  exact exact_annotation_from_checks annotation before after

def nativeAdministrativeReplayRoots (host : Host) : RootRelation :=
  ⟨fun first next =>
    (withAscriptionAliases (withIdentityAscriptions (principalRules host) host) host writtenFormationRank).moves first next ∨
      (endpointRepairAfterAscriptionRules host).moves first next ∨ (literalAnnotationRules host).moves first next⟩

theorem nativeAdministrativeReplayRoots_replayNatively (host : Host) : RootsReplayNatively host (nativeAdministrativeReplayRoots host) := by
  intro c n s decls first next root
  rcases root with original | endpoint | annotation
  · exact checkedPrincipalAscriptions_replayNatively host original
  · exact endpointRepairAfterAscription_replaysNatively host endpoint
  · exact literalAnnotationRules_replayNatively host annotation

theorem nativeAdministrativeReplayRoots_includeEndpoints (host : Host) :
    IncludesEndpointRepair (nativeAdministrativeReplayRoots host) host :=
  fun move => .inr (.inl (endpointRepairAfterAscription_includesRepair ⟨_, move, .refl _⟩))

def withReplayableCutShortcuts (base : RootRelation) (host : Host) : RootRelation :=
  ⟨fun first next => base.moves first next ∨ (endpointCutShortcutRules base host).moves first next⟩

/-- If the original competing inner roots replay, the lost-shell
shortcut has the same native replay at every context. Its actual
written expansion retains the shared endpoint repair and the
checked signed cut, so no new native equation is used. -/
theorem cutShortcutScriptConversion_replaysNative {base : RootRelation}
    (roots : RootsReplayNatively host base) (retained : IncludesEndpointRepair base host)
    {first next : ScriptClass s decls} (path : ScriptClassConversion (withReplayableCutShortcuts base host) first next)
    {read : SurfaceReading s} (checked : readScriptClass host first = some read) :
    ∃ result, readScriptClass host next = some result ∧ CompiledReadingConversion read result := by
  have original : ScriptClassConversion base first next := by
    apply path.of_root_expansions
    intro c n s decls before after root
    rcases root with old | shortcut
    · exact .single (.inl (.root (.inl old)))
    · exact endpointCutShortcut_expand shortcut retained
  exact original.replay_native roots checked

/-- All written term positions and finite script conversions are
covered for this checked root family. The exact compiler outputs,
and every pair of exact traces of them, join in native completion. -/
theorem administrativeScriptConversion_replaysCompleted {first next : CutSource s decls}
    (path : ScriptClassConversion (withReplayableCutShortcuts (nativeAdministrativeReplayRoots host) host)
      (scriptClass first) (scriptClass next))
    {read : SurfaceReading s} (checked : Derives host first read) :
    ∃ result, Derives host next result ∧
      ReductionJoin NativeCutProof.CompletedStep
        (NativeCutProof.completed (NativeCutProof.ofReading read))
        (NativeCutProof.completed (NativeCutProof.ofReading result)) ∧
      ∀ (left : ExactNativeTrace read first.explicitCuts) (right : ExactNativeTrace result next.explicitCuts),
        ReductionJoin NativeCutProof.CompletedStep (NativeCutProof.completed left.atProof) (NativeCutProof.completed right.atProof) := by
  obtain ⟨result, compiled, native⟩ := cutShortcutScriptConversion_replaysNative
    (nativeAdministrativeReplayRoots_replayNatively host) (nativeAdministrativeReplayRoots_includeEndpoints host) path checked.accepts
  exact ⟨result, eliminate_reflects host next result compiled, native.completed_join, native.completed_join_on_exactTraces⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
