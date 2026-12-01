import CubicalCodeExposurePrincipalOrigin

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin)
open FormationCompiler (Derivation UnitalPullStep)
open DependentPaths (endpointSite)
open NativeCutProof (ofReading CompiledReadingConversion)
open RankedOriginCompletion (emitted NativeJoin legacyCompiled_mixedJoin)
open CutBoundary (FullWall KanOperands KanPremises fullWallTarget upperWallCut upperWallFrame)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}
  {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)}
  {cap : SurfaceReading s} {box : KanOperands s}

/-- The raw full-wall cut contains two actual adjacent pulls. A
fixed-formation identity erasure cannot remove its normalizing wrapper. -/
theorem upperWallCut_unital_ne_literal (form : Derivation _ ambient.expected.type) (guard : WrittenFace s) (full : FullWall guard) :
    (Derivation.pull (Derivation.pull form guard.interpret.includeInterval)
      (upperWallCut decls guard full).geometry.map).unital ≠
    Derivation.pull (Derivation.pull form guard.interpret.includeInterval)
      (upperWallCut decls guard full).geometry.map := by
  intro fixed
  let first := guard.interpret.includeInterval
  let next := (upperWallCut decls guard full).geometry.map
  let original := Derivation.pull (Derivation.pull form first) next
  have fuses : UnitalPullStep original (form.fusedPull first next) := .fuse form first next
  change original.unital = original at fixed
  rw [← fixed] at fuses
  exact UnitalPullStep.unital_terminal original _ fuses

private theorem checked_ascription {type : ScheduledRussellProducts.Small c} {form : Derivation c type}
    {term : CutSource s decls} {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨type, form⟩)}
    (expected : Forms host s decls written ⟨⟨type, form⟩, metadata⟩)
    {raw : SurfaceReading s} (accepted : eliminateUnital host term = some raw)
    {picked : SurfaceAt s form} (selected : raw.coerce host.lexical.conversions form = some picked) :
    eliminateUnital host (.ascribeBuilt written term) = some (unitalReading (.ofDecorated picked.term)) := by
  change eliminateWith host unitalReading (.ascribeBuilt written term) = _
  simp only [eliminateWith]
  change ((do
    let formed ← infer host s decls written
    let raw ← eliminateUnital host term
    let selected ← raw.coerce host.lexical.conversions formed.expected.form
    return SurfaceReading.ofDecorated selected.term) : Option (SurfaceReading s)).map unitalReading = _
  rw [expected.accepts, accepted]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [selected]
  rfl

private theorem normalizedCut_accepts (cut : Lexical.SubstitutionContext)
    {body : CutSource cut.source cut.sourceDecls} {read : SurfaceReading cut.source}
    (accepted : eliminateUnital host body = some read) :
    eliminateUnital host (.cut cut body) = some (unitalReading (read.pull cut.target cut.geometry.map)) := by
  change eliminateWith host unitalReading (.cut cut body) = _
  simp only [eliminateWith]
  change ((eliminateUnital host body).map (fun read => read.pull cut.target cut.geometry.map)).map unitalReading = _
  rw [accepted]
  rfl

private theorem unital_member (input : SurfaceReading s) : (unitalReading input).member = input.member :=
  eq_of_heq (InferredMember.mk.inj (unitalReading_inferred input)).2.1

private theorem pulled_member {ctx : Presheaf.{0}} {m : Nat} {source : Telescope ctx m}
    (read : SurfaceReading source) (change : Map c ctx) : (read.pull s change).member = read.member.pull change :=
  eq_of_heq (InferredMember.mk.inj (read.pull_reading s change)).2.1

private theorem unital_formation (read : SurfaceReading s) :
    (unitalReading read).formation = read.formation.unital :=
  eq_of_heq (InferredMember.mk.inj (unitalReading_inferred read)).2.2

private theorem pull_formation {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
    (read : SurfaceReading source) (change : Map c old) :
    (read.pull s change).formation = Derivation.pull read.formation change :=
  eq_of_heq (InferredMember.mk.inj (read.pull_reading s change)).2.2

private theorem normalized_pull_key {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
    (read : SurfaceReading source) (change : Map c old) :
    (unitalReading ((unitalReading read).pull s change)).formation.unital = (Derivation.pull read.formation change).unital := by
  let mid : SurfaceReading s := (unitalReading read).pull s change
  have outer := congrArg (fun f : Derivation c mid.type => f.unital) (unital_formation mid)
  have idempotent := UnitalPullStep.unital_idempotent mid.formation
  have inside := congrArg (fun f : Derivation c mid.type => f.unital) (pull_formation (s := s) (unitalReading read) change)
  have natural := congrArg (fun f : Derivation old read.type => (Derivation.pull f change).unital) (unital_formation read)
  exact outer.trans (idempotent.trans (inside.trans (natural.trans (Derivation.unital_pull_unital read.formation change))))

private theorem normalized_pull_member {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
    (read : SurfaceReading source) (change : Map c old) :
    (unitalReading ((unitalReading read).pull s change)).member = read.member.pull change :=
  (unital_member _).trans ((pulled_member (unitalReading read) change).trans
    (congrArg (fun member => member.pull change) (unital_member read)))

private theorem cutStep_mixed {first next : NativeCutProof s} (step : NativeCutProof.Step first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  .single (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl step))))))))

private theorem ascription_mixed {before after : SurfaceReading s}
    {A : ScheduledRussellProducts.Small c} (form : Derivation c A)
    (sameType : before.type = after.type)
    (iso : FibrantIso before.type A)
    (joined : NativeJoin (emitted before) (emitted after)) :
    NativeJoin (emitted (.ofDecorated (.convert form iso before.term)))
      (emitted (.ofDecorated (.convert form (cast (congrArg (fun type => FibrantIso type A) sameType) iso) after.term))) := by
  cases before with
  | mk beforeType beforeMember beforeTerm =>
    cases after with
    | mk afterType afterMember afterTerm =>
      change beforeType = afterType at sameType
      subst afterType
      have observed := NativeCutProof.completedMixedJoin_preserves_unital joined
      rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact] at observed
      have same : beforeMember = afterMember := eq_of_heq (InferredMember.mk.inj observed).2.1
      subst afterMember
      exact NativeCutProof.completedMixedJoin_underPremise joined (NativeJudgement.convert form iso) (fun step => .convert form iso step)

private theorem mixedJoin_concat {first middle next : NativeCutProof.CompletedMixedProof s} (before : NativeJoin first middle)
    (after : NativeJoin middle next) : NativeJoin first next := by
  obtain ⟨_, left, midLeft⟩ := before
  obtain ⟨_, midRight, right⟩ := after
  obtain ⟨common, alongLeft, alongRight⟩ := NativeCutProof.completedMixed_confluent midLeft midRight
  exact ⟨common, left.trans alongLeft, right.trans alongRight⟩

open Lexical in
set_option maxHeartbeats 650000 in
/-- Both literal normalized compiler endpoints of the selected full
Kan wall check with the same complete observation. Native replay also
holds provided the actually normalized intermediate cut has a witnessed
native join to its raw cut. This condition is on a single checked wall. -/
theorem eliminateUnital_kanFull_of_cutJoin {arity : Nat} {family : Expr .formation n (s.dimensionCount + 1)}
    {capCode : CutSource s decls} {guards : Fin arity → WrittenFace s}
    {walls : ∀ i, CutSource (.dimension (.face s (guards i).interpret.face))
      (decls.faceExtension (guards i).interpret.face).dimensionExtension}
    {sides : ∀ i, SurfaceReading (.dimension (.face s (guards i).interpret.face))}
    (familyAt : Forms host s.dimension decls.dimensionExtension family ambient)
    (capAt : eliminateUnital host capCode = some cap) (wallsAt : ∀ i, eliminateUnital host (walls i) = some (sides i))
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩)
    (index : Fin arity) (full : FullWall (guards index))
    {wallType : Expr .formation n (s.dimensionCount + 1)} {upperType : Expr .formation n s.dimensionCount}
    {wallMetadata upperMetadata}
    (wallTypeAt : Forms host (.dimension (.face s (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension wallType
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallMetadata⟩)
    (upperTypeAt : Forms host s decls upperType ⟨⟨_, .pull ambient.expected.form (endpointSite c true)⟩, upperMetadata⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval) (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite c true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso)
    (stable : host.lexical.conversions.RespectsUnital) :
    let wall := SurfaceReading.ofDecorated (boundary.walls index).term
    let cut := upperWallCut decls (guards index) full
    let literal := wall.pull s cut.geometry.map
    let actual := unitalReading ((unitalReading wall).pull s cut.geometry.map)
    ∃ left right, eliminateUnital host (.compose family capCode guards walls) = some left ∧
      eliminateUnital host (fullWallTarget (guards index) full (walls index) wallType upperType) = some right ∧
      left.inferredMember = right.inferredMember ∧
      (NativeJoin (emitted literal) (emitted actual) → NativeJoin (emitted left) (emitted right)) := by
  intro wall cut literal actual
  let goal := Derivation.pull ambient.expected.form (endpointSite c true)
  let comparison := upperWallFrame decls (guards index) full ambient.expected.type
  let target : SurfaceAt s goal := ⟨_, .convert goal comparison.identityIso actual.term, rfl⟩
  let raw : SurfaceAt s goal := ⟨_, .convert goal comparison.identityIso literal.term, rfl⟩
  have wallForm : wall.formation = .pull ambient.expected.form (guards index).interpret.includeInterval :=
    (boundary.walls index).formation
  have literalForm : literal.formation = .pull wall.formation cut.geometry.map := wall.term.pull_formation s cut.geometry.map
  have sameKeys : actual.formation.unital = literal.formation.unital :=
    (normalized_pull_key wall cut.geometry.map).trans (congrArg Derivation.unital literalForm).symm
  have query : host.lexical.conversions.query actual.formation goal = some comparison.identityIso := by
    apply (stable.replay sameKeys rfl).trans
    rw [literalForm, wallForm]
    exact offered
  have selects : actual.coerce host.lexical.conversions goal = some target :=
    (actual.coerce_exact _ _ target).mpr ⟨_, query, rfl⟩
  have selectedWall : (sides index).coerce host.lexical.conversions (.pull ambient.expected.form (guards index).interpret.includeInterval) =
      some (boundary.walls index) := boundary.wallsChecked index
  have localRead := checked_ascription wallTypeAt (wallsAt index) selectedWall
  have atCut := normalizedCut_accepts cut localRead
  have output := checked_ascription upperTypeAt atCut selects
  have source : eliminateUnital host (.compose family capCode guards walls) = some (unitalReading boundary.result) := by
    change eliminateWith host unitalReading (.compose family capCode guards walls) = _
    simp only [eliminateWith]
    change ((do
      let type ← infer host s.dimension decls.dimensionExtension family
      let lower ← eliminateUnital host capCode
      let table ← allTable (fun i => eliminateUnital host (walls i))
      CutBoundary.compose host.lexical type lower ⟨arity, guards, table⟩) : Option (SurfaceReading s)).map unitalReading = _
    have allChecked := allTable_complete (fun i => eliminateUnital host (walls i)) sides wallsAt
    have composed := (CutBoundary.compose_exact host.lexical ambient cap ⟨arity, guards, sides⟩ boundary.result).mpr ⟨boundary, rfl⟩
    rw [familyAt.accepts, capAt, allChecked]
    simp only [Option.bind_eq_bind, Option.bind_some, composed, Option.map_some]
  have sameMember : actual.member = literal.member :=
    (normalized_pull_member wall cut.geometry.map).trans (pulled_member wall cut.geometry.map).symm
  have selected := boundary.upperWall_member (host := host) (decls := decls) index full
  have memberEq : DependentKan.compose boundary.fits = target.member :=
    selected.symm.trans (congrArg (DependentPiSigma.convert comparison.identityIso) sameMember.symm)
  have exactRead : boundary.result.inferredMember = (SurfaceReading.ofDecorated target.term).inferredMember :=
    boundary.result_reading.trans ((congrArg (fun member => InferredMember.mk _ member goal) memberEq).trans
      (SurfaceAt.literalReading target).symm)
  refine ⟨_, _, source, output, ?_, ?_⟩
  · rw [unitalReading_inferred, unitalReading_inferred, exactRead]
  · intro mid
    let reduct := NativeCutProof.fullKanCut decls boundary index full
    have beta : NativeCutProof.KanFullBeta (ofReading boundary.result) reduct := .contract decls boundary index full
    have initial : NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization (ofReading boundary.result) reduct := by
      have native := beta.contextual
      have legacy := NativeCutProof.withIdentityErasure_iff_compatible.mp
        (.inl (NativeCutProof.repairedBoundary_in_specialized (NativeCutProof.boundaryComputation_in_repaired native)))
      have included : NativeCutProof.NativeWithCutFusion (ofReading boundary.result) reduct :=
        NativeCutProof.contextualComputation_iff_compatible.mpr
          ((NativeCutProof.contextualComputation_iff_compatible.mp legacy).weakenRoots
            (roots := NativeJudgement.innermostCutRoots.union NativeCutProof.writtenReplayNativeRoots)
            (larger := NativeJudgement.innermostCutRoots.union NativeCutProof.nativeFusionRoots)
            (fun edge => edge.imp id Or.inl))
      exact .single (.inl (.inl (.inl (.inl (.inl (.inl (.inl included)))))))
    have execute : NativeCutProof.Step reduct (ofReading (.ofDecorated raw.term)) := by
      have literalProof := NativeJudgement.eliminateDecoratedAlong_read wall.term.read s cut.geometry.map
      have packed := congrArg (fun proof => NativeCutProof.mk _ _ (.convert goal comparison.identityIso proof.allowCuts)) literalProof
      change NativeCutProof.mk _ _ (.convert goal comparison.identityIso literal.term.read.allowCuts) = _ at packed
      rw [show ofReading (.ofDecorated raw.term) = _ from packed]
      exact .atProof (.convert goal comparison.identityIso (.contract cut.geometry.code wall.term.read))
    have targetReplay := ascription_mixed (before := literal) (after := actual) goal rfl comparison.identityIso mid
    exact unitalReading_preserves_completedMixedJoin (mixedJoin_concat
      (NativeCutProof.completedMixed_join_iff_original.mpr (initial.trans (cutStep_mixed execute))) targetReplay)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
