import CubicalNativeCanonicalFormationReplay
import CubicalUnitalSelectedWallEmission

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open DependentPaths (endpointSite)
open SimpleFunctions (ReductionJoin)
open CutBoundary (FullWall KanOperands KanPremises fullWallTarget upperWallCut upperWallFrame)
open NativeCutProof (CanonicalFormationStep canonicalFormationClass ofReading
  canonicalFormation_normalizedPull_join canonicalFormation_ascription_join canonicalFormation_join_under_unitalReading
  canonicalFormation_join_of_mixed canonicalFormation_join_trans)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}
  {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct c)} {cap : SurfaceReading s}

set_option maxHeartbeats 650000 in
/-- The two emitters use a single registry result. Their certificates
join in the presentation completion because their two possible
intermediate cuts join before the selected ascription is reapplied. -/
theorem selectedUpperWallEmissions_presentation_join {old : Presheaf.{0}} {k : Nat} {source : Telescope old k}
    {registry : Conversions} {read : SurfaceReading source} {change : Map c old}
    {A : Small c} {goal : Derivation c A} {first next : SurfaceReading s}
    (produced : selectedUpperWallEmissions registry read s change goal = some (first, next))
    (code : MixedSubstitution.Code c source change) :
    ReductionJoin CanonicalFormationStep (canonicalFormationClass (ofReading first))
      (canonicalFormationClass (ofReading next)) := by
  obtain ⟨iso, _, same⟩ := Option.map_eq_some_iff.mp produced
  cases same
  let literal := read.pull s change
  let actual := unitalReading ((unitalReading read).pull s change)
  have middle : ReductionJoin CanonicalFormationStep (canonicalFormationClass (ofReading actual))
      (canonicalFormationClass (ofReading literal)) := canonicalFormation_normalizedPull_join read code
  have lifted := canonicalFormation_ascription_join (first := actual) (next := literal) goal rfl iso middle
  exact canonicalFormation_join_under_unitalReading lifted

private theorem accepted_inferred_unital {term : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateUnital host term = some read) : read.inferredMember.unital = read.inferredMember :=
  congrArg (InferredMember.mk read.type read.member) (eliminateUnital_formation_fixed accepted)

open Lexical in
set_option maxHeartbeats 500000 in
/-- The original normalized compiler's actual selected full-wall
endpoint joins its source in the presentation completion. The
registry replays the selected comparison across unital formation;
the native chain uses the explicit compiler identity wrapper rule. -/
theorem eliminateUnital_kanFull_presentation_replay {arity : Nat} {family : Expr .formation n (s.dimensionCount + 1)}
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
    ∃ left right,
      eliminateUnital host (.compose family capCode guards walls) = some left ∧
      eliminateUnital host (fullWallTarget (guards index) full (walls index) wallType upperType) = some right ∧
      left.inferredMember = right.inferredMember ∧
      ReductionJoin CanonicalFormationStep (canonicalFormationClass (ofReading left))
        (canonicalFormationClass (ofReading right)) := by
  obtain ⟨left, leftAt, rightAt, prepared, _, literalReplay⟩ :=
    eliminateUnital_kanFull_alternative_emission familyAt capAt wallsAt boundary index full
      wallTypeAt upperTypeAt offered stable
  have alternate := selectedUpperWallEmissions_presentation_join prepared
    (upperWallCut decls (guards index) full).geometry.code
  have native := canonicalFormation_join_trans (canonicalFormation_join_of_mixed literalReplay) alternate.symm
  have same := NativeCutProof.canonicalFormation_join_observation native
  rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact,
    accepted_inferred_unital leftAt, accepted_inferred_unital rightAt] at same
  exact ⟨_, _, leftAt, rightAt, same, native⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
