import CubicalCanonicalFormationOrigin
import CubicalLiteralCompiledReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open SimpleFunctions (ReductionJoin)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

def literalPresentationComputations : ExactNativeComputations :=
  literalCompatibleComputations canonicalFormationPackedRoots

theorem canonicalFormation_admits_innermostCut :
    NativeJudgement.innermostCutRoots.Subset canonicalFormationPackedRoots :=
  fun root => .inl (.inl (.inl (.inl (cutSpecialization_admits_innermostCut root))))

def PresentationReadingReplay (first next : SurfaceReading s) : Prop :=
  first.inferredMember = next.inferredMember ∧
    ReductionJoin CanonicalFormationStep (canonicalFormationClass (ofReading first))
      (canonicalFormationClass (ofReading next))

theorem PresentationReadingReplay.to_compiled {first next : SurfaceReading s}
    (replay : PresentationReadingReplay first next) :
    CompiledReadingConversion first next literalPresentationComputations := by
  refine LiteralReadingReplay.to_compiled ⟨replay.1, ?_⟩
  exact (canonicalFormation_join_iff_conversion.mp replay.2).lift id (fun edge => .single
    (edge.imp nativeWithCanonicalFormation_iff_compatible.mp nativeWithCanonicalFormation_iff_compatible.mp))

theorem CompiledReadingConversion.to_presentation {first next : SurfaceReading s}
    (replay : CompiledReadingConversion first next literalPresentationComputations) :
    PresentationReadingReplay first next := by
  obtain ⟨observed, conversion⟩ := replay.to_literal canonicalFormation_admits_innermostCut
  exact ⟨observed, canonicalFormation_join_iff_conversion.mpr (conversion.lift id (fun edge => .single
    (edge.imp nativeWithCanonicalFormation_iff_compatible.mpr nativeWithCanonicalFormation_iff_compatible.mpr)))⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open NativeCutProof (PresentationReadingReplay literalPresentationComputations canonicalFormation_join_observation)
open CodeExposurePrincipalOrigin (presented)
open BoundSides (Dimension)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

abbrev PresentationOptionReplay (first next : Option (SurfaceReading s)) : Prop :=
  Option.Rel PresentationReadingReplay first next

theorem PresentationOptionReplay.to_compiled {first next : Option (SurfaceReading s)}
    (replay : PresentationOptionReplay first next) : CompiledReadingOptions literalPresentationComputations first next := by
  cases replay with
  | none => exact .none
  | some moved => exact .some moved.to_compiled

theorem CompiledReadingOptions.to_presentation {first next : Option (SurfaceReading s)}
    (replay : CompiledReadingOptions literalPresentationComputations first next) : PresentationOptionReplay first next := by
  cases replay with
  | none => exact .none
  | some moved => exact .some moved.to_presentation

theorem PresentationOptionReplay.recheck {first next : Option (SurfaceReading s)} {read : SurfaceReading s}
    (replay : PresentationOptionReplay first next) (checked : first = some read) :
    ∃ result, next = some result ∧ PresentationReadingReplay read result := by
  obtain ⟨result, accepted, path⟩ := replay.to_compiled.recheck checked
  exact ⟨result, accepted, path.to_presentation⟩

theorem PresentationOptionReplay.of_checked_join {first next : CutSource s decls} {left right : SurfaceReading s}
    (before : eliminateUnital host first = some left) (after : eliminateUnital host next = some right)
    (joined : CanonicalFormationOrigin.NativeJoin (CanonicalFormationOrigin.emitted left)
      (CanonicalFormationOrigin.emitted right)) :
    PresentationOptionReplay (eliminateUnital host first) (eliminateUnital host next) := by
  have same := canonicalFormation_join_observation joined
  have leftFixed : left.inferredMember.unital = left.inferredMember :=
    congrArg (InferredMember.mk left.type left.member) (eliminateUnital_formation_fixed before)
  have rightFixed : right.inferredMember.unital = right.inferredMember :=
    congrArg (InferredMember.mk right.type right.member) (eliminateUnital_formation_fixed after)
  rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact, leftFixed, rightFixed] at same
  rw [before, after]
  exact .some ⟨same, joined⟩

/-- The Path rule replays with no extra premise about the normalized
body. An accepted body supplies the certificates and a rejected body
causes both terms to reject. -/
theorem eliminateUnital_computedPath_presentation_options {body : CutSource s.dimension decls.dimensionExtension}
    (position : Dimension s.dimensionCount) :
    PresentationOptionReplay (eliminateUnital host (.pathApply (.pathAbstract body) position))
      (eliminateUnital host (.cut (Lexical.SubstitutionContext.singleDimension decls position) body)) := by
  cases found : eliminateUnital host body with
  | none =>
    let change := Lexical.SubstitutionContext.singleDimension decls position
    change PresentationOptionReplay
      (((((eliminateUnital host body).map (fun reading => SurfaceReading.ofDecorated (.pathAbstract reading.term))).map
        unitalReading).bind (fun reading => reading.pathApplyScoped position)).map unitalReading)
      (((eliminateUnital host body).map (fun reading => reading.pull s change.geometry.map)).map unitalReading)
    rw [found]
    exact .none
  | some actual =>
    obtain ⟨_, _, before, after, joined⟩ := eliminateUnital_computedPath found position
    exact PresentationOptionReplay.of_checked_join before after (NativeCutProof.canonicalFormation_join_of_mixed joined)

def PresentationRootReplay (host : Host) (rule : RootRelation) : Prop :=
  ∀ {site : Presheaf.{0}} {k : Nat} {scope : Telescope site k} {variables : VariableDeclarations scope}
    {first next : CutSource scope variables}, rule.moves first next →
      PresentationOptionReplay (eliminateUnital host first) (eliminateUnital host next)

/-- Recheck an actual written step in the presentation completion. The
root witness suffices even under dependent application and boundary
selection. Rejected compiler outcomes also agree. -/
theorem ContextStep.replay_normalized_presentation {rule : RootRelation} {first next : CutSource s decls}
    (move : ContextStep rule first next) (roots : PresentationRootReplay host rule) :
    PresentationOptionReplay (eliminateUnital host first) (eliminateUnital host next) := by
  have compiled : CompiledNormalizedRootReplay literalPresentationComputations host rule :=
    fun root => (roots root).to_compiled
  exact (move.replay_normalized_compiled compiled).to_presentation

/-- Reindex a root relation by the presentation actually inspected by
the compiler. The written origin still uses the unmodified relation. -/
def presentedRootRules (rule : RootRelation) : RootRelation :=
  ⟨fun first next => ∃ rawFirst rawNext, rule.moves rawFirst rawNext ∧ presented rawFirst = first ∧ presented rawNext = next⟩

theorem ContextStep.in_presentation {rule : RootRelation} {first next : CutSource s decls}
    (move : ContextStep rule first next) :
    ContextStep (presentedRootRules rule) (presented first) (presented next) := by
  induction move with
  | root step => exact .root ⟨_, _, step, rfl, rfl⟩
  | ascribeBuilt type _ ih => exact .ascribeBuilt (UniverseReduction.normalize type) ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuilt (UniverseReduction.normalize (.decode code)) ih
  | cut change _ ih => exact .cut change ih
  | lambda head _ ih => exact .lambda head ih
  | applyFn arg _ ih => exact .applyFn (presented arg) ih
  | applyArg fn _ ih => exact .applyArg (presented fn) ih
  | pairLeft head tail right _ ih => exact .pairLeft head tail (presented right) ih
  | pairRight head tail left _ ih => exact .pairRight head tail (presented left) ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathLower family upper body _ ih => exact .pathLower (UniverseReduction.normalize family) (presented upper) (presented body) ih
  | pathUpper family lower body _ ih => exact .pathUpper (UniverseReduction.normalize family) (presented lower) (presented body) ih
  | pathBody family lower upper _ ih => exact .pathBody (UniverseReduction.normalize family) (presented lower) (presented upper) ih
  | pathApply position _ ih => exact .pathApply position ih
  | glueBase formed part _ ih => exact .glueBase formed (presented part) ih
  | gluePart formed base _ ih => exact .gluePart formed (presented base) ih
  | unglue _ ih => exact .unglue ih
  | composeCap family guards walls _ ih =>
    exact .composeCap (UniverseReduction.normalize family) guards (fun i => presented (walls i)) ih
  | composeWall family cap guards index _ others ih =>
    exact .composeWall (UniverseReduction.normalize family) (presented cap) guards index ih
      (fun j different => congrArg presented (others j different))

/-- The original principal root and the replay of its actual prepared
inputs are independent witnesses. Only the latter is transported
through the checking contexts. -/
def ReplayedPrincipalRoot (host : Host) (first next : CutSource s decls) : Prop :=
  PrincipalRoot host first next ∧
    PresentationOptionReplay (eliminateUnital host (presented first)) (eliminateUnital host (presented next))

def replayedPrincipalRules (host : Host) : RootRelation := ⟨ReplayedPrincipalRoot host⟩

theorem ReplayedPrincipalRoot.of_prepared_join {first next : CutSource s decls} {left right : SurfaceReading s}
    (actual : PrincipalRoot host first next)
    (before : eliminateUnital host (presented first) = some left) (after : eliminateUnital host (presented next) = some right)
    (joined : CanonicalFormationOrigin.NativeJoin (CanonicalFormationOrigin.emitted left)
      (CanonicalFormationOrigin.emitted right)) : ReplayedPrincipalRoot host first next :=
  ⟨actual, PresentationOptionReplay.of_checked_join before after joined⟩

theorem ReplayedPrincipalRoot.path {body : CutSource s.dimension decls.dimensionExtension}
    {read : SurfaceReading s.dimension} (old : Derives host body read) (position : Dimension s.dimensionCount) :
    ReplayedPrincipalRoot host (.pathApply (.pathAbstract body) position)
      (.cut (Lexical.SubstitutionContext.singleDimension decls position) body) :=
  ⟨.path old position, eliminateUnital_computedPath_presentation_options (body := presented body) position⟩

open FormationCompiler (Derivation) in
open DependentPaths (endpointSite) in
open CutBoundary (FullWall KanPremises fullWallTarget upperWallCut upperWallFrame) in
/-- The checked full-wall rule supplies a prepared root at any written
position. The cap and walls only need their actual compiler results. -/
theorem ReplayedPrincipalRoot.kanFull {arity : Nat} {family : Expr .formation n (s.dimensionCount + 1)}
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
    : ReplayedPrincipalRoot host (.compose family capCode guards walls)
      (fullWallTarget (guards index) full (walls index) wallType upperType) := by
  obtain ⟨_, _, leftAt, rightAt, _, joined⟩ :=
    eliminateUnital_kanFull_presentation_replay familyAt capAt wallsAt boundary index full wallTypeAt upperTypeAt offered stable
  exact ReplayedPrincipalRoot.of_prepared_join legacy leftAt rightAt joined

theorem replayedPrincipalRules_have_prepared_replay : PresentationRootReplay host (presentedRootRules (replayedPrincipalRules host)) := by
  rintro _ _ _ _ _ _ ⟨_, _, ⟨_, checked⟩, rfl, rfl⟩
  exact checked

/-- Lift the checked prepared rewrite into the shared graph of original
written origins. The representations may already include any certified
unit and cut-fusion normalization. -/
theorem CanonicalFormationOrigin.principal_of_compiler_representatives
    {first next preparedFirst preparedNext : CutSource s decls} {rule : RootRelation}
    (actual : ContextStep (principalRules host) first next)
    (prepared : ContextStep rule preparedFirst preparedNext)
    (roots : PresentationRootReplay host rule)
    (firstRep : canonicalUnitalClass (scriptClass (presented first)) = scriptClass preparedFirst)
    (nextRep : canonicalUnitalClass (scriptClass (presented next)) = scriptClass preparedNext)
    {value : SurfaceReading s} (checked : eliminateCanonicalExposure host (scriptClass first) = some value) :
    CanonicalFormationOrigin.PrincipalStep host (scriptClass first) (scriptClass next) := by
  have before : eliminateCanonicalExposure host (scriptClass first) = eliminateUnital host preparedFirst := by
    rw [CodeExposurePrincipalOrigin.compiler_presents, OriginCompletion.canonicalCompiler, firstRep]
    rfl
  have after : eliminateCanonicalExposure host (scriptClass next) = eliminateUnital host preparedNext := by
    rw [CodeExposurePrincipalOrigin.compiler_presents, OriginCompletion.canonicalCompiler, nextRep]
    rfl
  obtain ⟨result, accepted, replay⟩ := (prepared.replay_normalized_presentation roots).recheck (before.symm.trans checked)
  exact ⟨⟨first, next, actual, rfl, rfl⟩, value, result, checked, after.trans accepted, replay.2⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
