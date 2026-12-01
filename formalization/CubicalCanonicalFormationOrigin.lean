import CubicalUnitalKanPresentationReplay
import CubicalUnitalRussellPrincipal

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CanonicalFormationOrigin

open SimpleFunctions (ReductionPath ReductionJoin)
open CertifiedPeakCompletion (RankOrder Signed)
open RankedOriginCompletion (WrittenSystem WrittenConversion)
open FormationCompiler (Derivation)
open DependentPaths (endpointSite)
open CutBoundary (FullWall KanPremises fullWallTarget upperWallCut upperWallFrame)
open NativeCutProof (CanonicalFormationProof CanonicalFormationStep NativeWithCanonicalFormation
  canonicalFormationClass canonicalFormation_join_trans canonicalFormation_join_of_mixed
  canonicalFormation_reaches_cutFree canonicalFormation_join_observation allFrameRetagRank ofReading)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

abbrev NativeJoin (first next : CanonicalFormationProof s) : Prop := ReductionJoin CanonicalFormationStep first next

abbrev emitted (reading : SurfaceReading s) : CanonicalFormationProof s := canonicalFormationClass (ofReading reading)

/-- A principal step still requires the actual source rule. Its
computed outputs are checked by the existing canonical compiler,
with proof replay now verified in the presentation completion. -/
def PrincipalStep (host : Host) (first next : ScriptClass s decls) : Prop :=
  QuotientScriptStep (principalRules host) first next ∧
    ∃ left right, eliminateCanonicalExposure host first = some left ∧ eliminateCanonicalExposure host next = some right ∧
      NativeJoin (emitted left) (emitted right)

def system (host : Host) : WrittenSystem s decls ((Nat × Nat) × Nat) where
  moves first next := QuotientScriptStep (checkedCodeExposureRules host) first next ∨
    PrincipalStep host first next ∨ CodeExposurePrincipalOrigin.RussellStep host first next
  rank := checkedCodeExposureRank
  decreases move := by
    rcases move with written | ⟨⟨_, _, root, rfl, rfl⟩, _⟩ | russell
    · exact checkedCodeExposure_rank_lt written
    · exact .left _ _ (.left _ _ (root.decreases (principalRules_decrease host)))
    · exact (CodeExposurePrincipalOrigin.russellSystem host).decreases (.inr russell)

theorem includes_previous {first next : ScriptClass s decls}
    (move : (CodeExposurePrincipalOrigin.system host).moves first next) : (system host).moves first next := by
  rcases move with administrative | ⟨root, l, r, checkedLeft, checkedRight, native⟩
  · exact .inl administrative
  · exact .inr (.inl ⟨root, l, r, checkedLeft, checkedRight, canonicalFormation_join_of_mixed native⟩)

theorem includes_russell {first next : ScriptClass s decls}
    (move : (CodeExposurePrincipalOrigin.russellSystem host).moves first next) : (system host).moves first next :=
  move.elim includes_previous (fun verified => .inr (.inr verified))

theorem replay_edge {first next : ScriptClass s decls} {left : SurfaceReading s}
    (move : Signed (system host).moves first next)
    (accepted : eliminateCanonicalExposure host first = some left) :
    ∃ right, eliminateCanonicalExposure host next = some right ∧ NativeJoin (emitted left) (emitted right) := by
  rcases move with (admin | ⟨_, before, after, atBefore, atAfter, joined⟩ | ⟨_, russell⟩) |
    (admin | ⟨_, before, after, atBefore, atAfter, joined⟩ | ⟨_, russell⟩)
  · exact ⟨left, (eliminateCanonicalExposure_step host admin).symm.trans accepted, ReductionJoin.refl _ _⟩
  · exact ⟨after, atAfter, Option.some.inj (atBefore.symm.trans accepted) ▸ joined⟩
  · obtain ⟨right, checked, _, joined⟩ := russell.recheck accepted
    exact ⟨right, checked, canonicalFormation_join_of_mixed joined⟩
  · exact ⟨left, (eliminateCanonicalExposure_step host admin).trans accepted, ReductionJoin.refl _ _⟩
  · exact ⟨before, atBefore, Option.some.inj (atAfter.symm.trans accepted) ▸ joined.symm⟩
  · obtain ⟨right, checked, _, joined⟩ := russell.symm.recheck accepted
    exact ⟨right, checked, canonicalFormation_join_of_mixed joined⟩

structure State (host : Host) (s : Telescope c n) (decls : VariableDeclarations s) where
  origin : ScriptClass s decls
  proof : CanonicalFormationProof s
  witness : ∃ reading, eliminateCanonicalExposure host origin = some reading ∧ NativeJoin (emitted reading) proof

def fromReading {origin : ScriptClass s decls} {reading : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host origin = some reading) : State host s decls :=
  ⟨origin, emitted reading, ⟨reading, accepted, ReductionJoin.refl _ _⟩⟩

inductive BaseStep (host : Host) : State host s decls → State host s decls → Prop where
  | written {first next} (move : (system host).moves first.origin next.origin)
      (same : first.proof = next.proof) : BaseStep host first next
  | native {first next} (same : first.origin = next.origin)
      (move : CanonicalFormationStep first.proof next.proof) : BaseStep host first next

def rank (state : State host s decls) :
    ((Nat × Nat) × Nat) × (((((Nat × Nat) × Nat) × Nat) × Nat) × Nat) :=
  ((system host).rank state.origin,
    CertifiedPeakCompletion.levelRank allFrameRetagRank NativeWithCanonicalFormation state.proof)

private theorem BaseStep.decreases {first next : State host s decls} (step : BaseStep host first next) :
    RankOrder.lt (rank next) (rank first) := by
  cases step with
  | written move _ => exact .left _ _ ((system host).decreases move)
  | native same move =>
    apply Prod.lex_def.mpr
    refine .inr ⟨congrArg (system host).rank same.symm, ?_⟩
    obtain ⟨left, right, fromEq, toEq, _, smaller⟩ := move
    change RankOrder.lt
      (CertifiedPeakCompletion.levelRank allFrameRetagRank NativeWithCanonicalFormation next.proof)
      (CertifiedPeakCompletion.levelRank allFrameRetagRank NativeWithCanonicalFormation first.proof)
    rw [← fromEq, ← toEq]
    exact smaller

abbrev Completed (host : Host) (s : Telescope c n) (decls : VariableDeclarations s) :=
  CertifiedPeakCompletion.Level (rank (host := host) (s := s) (decls := decls)) (BaseStep host)

def complete (state : State host s decls) : Completed host s decls :=
  CertifiedPeakCompletion.atLevel rank (BaseStep host) state

abbrev Step (first next : Completed host s decls) : Prop :=
  CertifiedPeakCompletion.Step (rank (host := host)) (BaseStep host) first next

theorem complete_step {first next : State host s decls} (move : BaseStep host first next) :
    Step (complete first) (complete next) :=
  ⟨first, next, rfl, rfl, .basis (.inl move) (RankOrder.leOfLt move.decreases), move.decreases⟩

theorem stronglyNormalizing : WellFounded (fun next first : Completed host s decls => Step first next) :=
  CertifiedPeakCompletion.stronglyNormalizing rank (BaseStep host)

theorem confluent {source first next : Completed host s decls}
    (left : ReductionPath Step source first) (right : ReductionPath Step source next) : ReductionJoin Step first next :=
  CertifiedPeakCompletion.confluent rank (BaseStep host) left right

private theorem reversePath {P : Type u} {rel : P → P → Prop} {first next : P}
    (path : ReductionPath (Signed rel) first next) : ReductionPath (Signed rel) next first := by
  induction path with
  | refl => exact .refl _
  | more edge _ rest => exact rest.trans (.single (edge.elim Or.inr Or.inl))

private theorem written_projection {first next : State host s decls} (move : BaseStep host first next) :
    WrittenConversion (system host) first.origin next.origin := by
  cases move with
  | written step _ => exact .single (.inl step)
  | native same _ => exact same ▸ .refl _

private theorem native_projection {first next : State host s decls}
    (path : ReductionPath (Signed (BaseStep host)) first next) : NativeJoin first.proof next.proof := by
  have edgeJoin {a b : State host s decls} (move : BaseStep host a b) : NativeJoin a.proof b.proof := by
    cases move with
    | written _ same => exact same ▸ ReductionJoin.refl _ _
    | native _ step => exact ⟨_, .single step, .refl _⟩
  induction path with
  | refl => exact ReductionJoin.refl _ _
  | more edge _ rest => exact canonicalFormation_join_trans (edge.elim edgeJoin (fun back => (edgeJoin back).symm)) rest

private theorem support_after_native {origin : ScriptClass s decls} {first next : CanonicalFormationProof s}
    (support : ∃ read, eliminateCanonicalExposure host origin = some read ∧ NativeJoin (emitted read) first)
    (path : ReductionPath CanonicalFormationStep first next) :
    ∃ read, eliminateCanonicalExposure host origin = some read ∧ NativeJoin (emitted read) next := by
  obtain ⟨read, checked, joined⟩ := support
  exact ⟨read, checked, canonicalFormation_join_trans joined ⟨_, path, .refl _⟩⟩

private theorem follow_native {first : State host s decls} {target : CanonicalFormationProof s}
    (path : ReductionPath CanonicalFormationStep first.proof target) :
    ∃ next : State host s decls, next.origin = first.origin ∧ next.proof = target ∧
      ReductionPath (Signed (BaseStep host)) first next := by
  have go {a b : CanonicalFormationProof s} (path : ReductionPath CanonicalFormationStep a b) :
      ∀ start : State host s decls, start.proof = a → ∃ next : State host s decls,
        next.origin = start.origin ∧ next.proof = b ∧ ReductionPath (Signed (BaseStep host)) start next := by
    induction path with
    | refl => exact fun start fixed => ⟨start, rfl, fixed, .refl _⟩
    | @more a b c step _ rest =>
      intro start fixed
      have edge : CanonicalFormationStep start.proof b := fixed.symm ▸ step
      let middle : State host s decls := ⟨start.origin, b, support_after_native start.witness (.single edge)⟩
      have linked : BaseStep host start middle := .native rfl edge
      obtain ⟨next, same, value, tail⟩ := rest middle rfl
      exact ⟨next, same, value, .more (.inl linked) tail⟩
  exact go path first rfl

private theorem follow_written {first : State host s decls} {target : ScriptClass s decls}
    (path : WrittenConversion (system host) first.origin target) :
    ∃ next : State host s decls, next.origin = target ∧ next.proof = first.proof ∧
      ReductionPath (Signed (BaseStep host)) first next := by
  have go {a b : ScriptClass s decls} (path : WrittenConversion (system host) a b) :
      ∀ start : State host s decls, start.origin = a → ∃ next : State host s decls,
        next.origin = b ∧ next.proof = start.proof ∧ ReductionPath (Signed (BaseStep host)) start next := by
    induction path with
    | refl => exact fun start fixed => ⟨start, fixed, rfl, .refl _⟩
    | @more a b c step _ rest =>
      intro start fixed
      have edge : Signed (system host).moves start.origin b := fixed.symm ▸ step
      obtain ⟨read, accepted, joined⟩ := start.witness
      obtain ⟨newRead, checked, moved⟩ := replay_edge edge accepted
      let middle : State host s decls := ⟨b, start.proof, ⟨newRead, checked, canonicalFormation_join_trans moved.symm joined⟩⟩
      have linked : Signed (BaseStep host) start middle :=
        edge.imp (fun forward => .written forward rfl) (fun backward => .written backward rfl)
      obtain ⟨next, same, value, tail⟩ := rest middle rfl
      exact ⟨next, same, value, .more linked tail⟩
  exact go path first rfl

private theorem align_same_origin {first next : State host s decls} (same : first.origin = next.origin) :
    ReductionPath (Signed (BaseStep host)) first next := by
  obtain ⟨read, checked, left⟩ := first.witness
  obtain ⟨newRead, accepted, right⟩ := next.witness
  have reads : read = newRead := Option.some.inj (checked.symm.trans ((congrArg (eliminateCanonicalExposure host) same).trans accepted))
  subst newRead
  obtain ⟨shared, toFirst, toNext⟩ := canonicalFormation_join_trans left.symm right
  obtain ⟨a, aOrigin, aProof, aPath⟩ := follow_native toFirst
  obtain ⟨b, bOrigin, bProof, bPath⟩ := follow_native toNext
  have eq : a = b := by
    have originEq := aOrigin.trans (same.trans bOrigin.symm)
    have proofEq := aProof.trans bProof.symm
    cases a
    cases b
    cases originEq
    cases proofEq
    rfl
  exact aPath.trans (eq.symm ▸ reversePath bPath)

/-- The enlarged proof presentation retains exactly the certified
written conversion at a checked origin. Native metadata erasure
alone cannot identify distinct written origins. -/
theorem join_iff_written {first next : State host s decls} :
    ReductionJoin Step (complete first) (complete next) ↔ WrittenConversion (system host) first.origin next.origin := by
  have criterion := CertifiedPeakCompletion.join_iff_conversion rank (BaseStep host) first next
  constructor
  · intro joined
    exact (criterion.mp joined).lift State.origin (fun move =>
      move.elim written_projection (fun back => reversePath (written_projection back)))
  · intro written
    obtain ⟨middle, origin, _, fromFirst⟩ := follow_written written
    exact criterion.mpr (fromFirst.trans (align_same_origin origin))

theorem emissions_join_iff_written {first next : CutSource s decls} {left right : SurfaceReading s}
    (atFirst : eliminateCanonicalExposure host (scriptClass first) = some left)
    (atNext : eliminateCanonicalExposure host (scriptClass next) = some right) :
    ReductionJoin Step (complete (fromReading atFirst)) (complete (fromReading atNext)) ↔
      WrittenConversion (system host) (scriptClass first) (scriptClass next) :=
  join_iff_written

theorem reaches_cutFree {input : State host s decls} :
    ∃ (normal : State host s decls) (read : SurfaceReading s),
      ReductionPath Step (complete input) (complete normal) ∧
      (∀ after, ¬ Step (complete normal) after) ∧
      (∀ after, ¬ (system host).moves normal.origin after) ∧
      normal.proof = emitted read ∧ NativeJoin input.proof (emitted read) := by
  obtain ⟨level, path, terminal⟩ := CertifiedPeakCompletion.reaches_normal rank (BaseStep host) (complete input)
  obtain ⟨normal, rfl⟩ := Quotient.exists_rep level
  have nativeTerminal : ∀ after, ¬ CanonicalFormationStep normal.proof after := by
    intro after move
    let next : State host s decls := ⟨normal.origin, after, support_after_native normal.witness (.single move)⟩
    exact terminal (complete next) (complete_step (.native rfl move))
  have writtenTerminal : ∀ after, ¬ (system host).moves normal.origin after := by
    intro origin move
    obtain ⟨read, accepted, joined⟩ := normal.witness
    obtain ⟨nextRead, checked, replayed⟩ := replay_edge (.inl move) accepted
    let next : State host s decls := ⟨origin, normal.proof, ⟨nextRead, checked, canonicalFormation_join_trans replayed.symm joined⟩⟩
    exact terminal (complete next) (complete_step (.written move rfl))
  obtain ⟨native, represents⟩ := Quotient.exists_rep normal.proof
  obtain ⟨read, reduction, _, _⟩ := canonicalFormation_reaches_cutFree native
  have nativePath : ReductionPath CanonicalFormationStep normal.proof (emitted read) := represents ▸ reduction
  have exactNative := nativePath.eq_of_normal nativeTerminal
  have convert := (CertifiedPeakCompletion.join_iff_conversion rank (BaseStep host) input normal).mp ⟨_, path, .refl _⟩
  exact ⟨normal, read, path, terminal, writtenTerminal, exactNative,
    exactNative ▸ native_projection convert⟩

/-- The terminal joint state emits a native certificate read by every
receiver at the selected compiler's exact prepared observation. -/
theorem emissions_reaches_cutFree {written : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host (scriptClass written) = some read) :
    ∃ (terminal : State host s decls) (output : ParameterSurface s),
      ReductionPath Step (complete (fromReading accepted)) (complete terminal) ∧
      (∀ after, ¬ Step (complete terminal) after) ∧
      (∀ after, ¬ (system host).moves terminal.origin after) ∧
      output.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = observeUnital host (CodeExposurePrincipalOrigin.presented written) := by
  obtain ⟨terminal, native, path, noStep, writtenTerminal, _, joined⟩ :=
    reaches_cutFree (input := fromReading accepted)
  have observed := eliminateCanonicalExposure_exact host written
  rw [accepted] at observed
  change some read.inferredMember = observeUnital host (CodeExposurePrincipalOrigin.presented written) at observed
  have normal := observeUnital_fixed host (CodeExposurePrincipalOrigin.presented written)
  rw [← observed] at normal
  change NativeJoin (emitted read) (emitted native) at joined
  have replay := canonicalFormation_join_observation joined
  rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact] at replay
  refine ⟨terminal, .decorated (unitalReading native).term, path, noStep, writtenTerminal, trivial, fun _ => ?_⟩
  change some (unitalReading native).inferredMember = _
  rw [unitalReading_inferred, ← replay]
  exact normal.trans observed

private def outerCut : CutSource s decls → Bool
  | .cut _ _ => true
  | _ => false

private theorem GeometricUnitalCut.source_is_cut {first next : CutSource s decls}
    (root : GeometricUnitalCut first next) : outerCut first = true := by
  cases root <;> rfl

private theorem ascription_canonical {written : Expr .formation n s.dimensionCount} {term : CutSource s decls}
    (fixed : canonicalUnitalClass (scriptClass term) = scriptClass term) :
    canonicalUnitalClass (scriptClass (.ascribeBuilt written term)) = scriptClass (.ascribeBuilt written term) := by
  have noStep := canonicalUnitalClass_terminal (scriptClass term)
  rw [fixed] at noStep
  have inside := (unitalClass_terminal_iff_noGeometricStep term).mp noStep
  symm
  apply canonicalUnitalClass_unique (.refl _)
  apply (unitalClass_terminal_iff_noGeometricStep _).mpr
  intro _ step
  cases step with
  | root edge =>
    have cut := GeometricUnitalCut.source_is_cut (show GeometricUnitalCut _ _ from edge)
    cases cut
  | ascribeBuilt _ next => exact inside _ next

private theorem compiler_fixed (written : CutSource s decls)
    (fixed : canonicalUnitalClass (scriptClass (CodeExposurePrincipalOrigin.presented written)) =
      scriptClass (CodeExposurePrincipalOrigin.presented written)) :
    eliminateCanonicalExposure host (scriptClass written) = eliminateUnital host (CodeExposurePrincipalOrigin.presented written) := by
  rw [CodeExposurePrincipalOrigin.compiler_presents, OriginCompletion.canonicalCompiler, fixed]
  rfl

open CodeExposurePrincipalOrigin (presented presented_cutFree) in
set_option maxHeartbeats 950000 in
/-- The shared canonical compiler supports actual selected full-wall
Kan beta alongside the preceding cut, annotation, exposure, Path,
lambda, Sigma, Glue and Russell rules. Its written origins still
record exactly the checked principal step. -/
theorem kanFull {arity : Nat} {family : Expr .formation n (s.dimensionCount + 1)}
    {capCode : CutSource s decls} {guards : Fin arity → WrittenFace s}
    {walls : ∀ i, CutSource (.dimension (.face s (guards i).interpret.face))
      (decls.faceExtension (guards i).interpret.face).dimensionExtension}
    {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)} {cap : SurfaceReading s}
    {sides : ∀ i, SurfaceReading (.dimension (.face s (guards i).interpret.face))}
    (familyAt : Forms host s.dimension decls.dimensionExtension (UniverseReduction.normalize family) ambient)
    (capAt : eliminateUnital host (presented capCode) = some cap)
    (wallsAt : ∀ i, eliminateUnital host (presented (walls i)) = some (sides i))
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩)
    (index : Fin arity) (full : FullWall (guards index))
    {wallType : Expr .formation n (s.dimensionCount + 1)} {upperType : Expr .formation n s.dimensionCount}
    {wallMetadata upperMetadata}
    (wallTypeAt : Forms host (.dimension (.face s (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension (UniverseReduction.normalize wallType)
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallMetadata⟩)
    (upperTypeAt : Forms host s decls (UniverseReduction.normalize upperType)
      ⟨⟨_, .pull ambient.expected.form (endpointSite c true)⟩, upperMetadata⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval)
        (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite c true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso)
    (stable : host.lexical.conversions.RespectsUnital)
    (legacy : PrincipalRoot host (.compose family capCode guards walls)
      (fullWallTarget (guards index) full (walls index) wallType upperType))
    (capFree : capCode.SourceCutFree) (wallFree : ∀ i, (walls i).SourceCutFree) :
    PrincipalStep host (scriptClass (.compose family capCode guards walls))
      (scriptClass (fullWallTarget (guards index) full (walls index) wallType upperType)) := by
  let before : CutSource s decls := .compose family capCode guards walls
  let after := fullWallTarget (guards index) full (walls index) wallType upperType
  let cut := upperWallCut decls (guards index) full
  have beforeFree : (presented before).SourceCutFree := (presented_cutFree before).mpr ⟨capFree, wallFree⟩
  have wallPrepared : (presented (walls index)).SourceCutFree := (presented_cutFree _).mpr (wallFree index)
  have nonunit : ¬ (cut.n = cut.m ∧ cut.source.dimensionCount = cut.target.dimensionCount) := by
    rintro ⟨_, same⟩
    change s.dimensionCount + 1 = s.dimensionCount at same
    omega
  have innerFixed := canonicalUnital_single_nondegenerate_cut
    (ctx := cut) (body := .ascribeBuilt (UniverseReduction.normalize wallType) (presented (walls index))) wallPrepared nonunit
  have afterFixed : canonicalUnitalClass (scriptClass (presented after)) = scriptClass (presented after) :=
    ascription_canonical innerFixed
  obtain ⟨left, right, leftAt, rightAt, _, joined⟩ :=
    eliminateUnital_kanFull_presentation_replay familyAt capAt wallsAt boundary index full wallTypeAt upperTypeAt offered stable
  exact ⟨⟨before, after, .root legacy, rfl, rfl⟩, left, right,
    (compiler_fixed before beforeFree.canonicalUnital_eq).trans leftAt,
    (compiler_fixed after afterFixed).trans rightAt, joined⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.CanonicalFormationOrigin
