import CubicalSignatureNativeGlobalCrossReplay
import CubicalSignatureNativeCompiledBoundaryRefinementExample

namespace NatCubical.Glue.Sections.SignatureNativeIndependentBoundaryRechecks

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive composite)
open SignatureNativeCompiledBoundaryComparison (Cross computed rule_eq)
open SignatureNativeGlobalCrossReplay (Rechecks FaceAgreement checked_comparison same_source cross)
open SignatureNativeTwoSpellingCech (Witness Spelling)

universe u

noncomputable section

section Contextual

variable {host : Host.{u}} {old : Scope.{u}} (before : PrefixRead host old) (converts : Reflexive host) (side : Bool)

private abbrev scope := SignatureNativeTorusProjectionCorner.scope before
private abbrev retained := SignatureNativeTorusProjectionCorner.retained before

private theorem checked_unique {scope : Scope.{u}} {written : RawTerm} {code : Map scope.total russellUniverse.{u}}
    (left right : Checked host scope written code) : left.member = right.member := by
  have value := Option.some.inj (left.checked.symm.trans right.checked)
  have selected := Option.some.inj (left.erased.symm.trans ((congrArg Value.eraseCore value).trans right.erased))
  exact eq_of_heq (Synthesized.member.inj selected).2

/-- Choose the common source using the original accepted native J,
    independently of either original face cover or its corner choices. -/
def globalSource : Checked host (scope before) (composite side) before.loopCode := by
  have existsRead : Nonempty (Checked host (scope before) (composite side) before.loopCode) := by
    obtain ⟨found, member, _, selected, _⟩ := (retained before).composite_reads converts side
    have erased : found.output.eraseCore = some (.member before.loopCode member) :=
      (congrArg Value.eraseCore selected).trans rfl
    exact ⟨⟨found.output, found.checks, member, erased⟩⟩
  exact Classical.choice existsRead

private def atFace (face : Guard (scope before).base) :=
  let move := lexicalMap (scope before) face
  let original := retained before
  SignatureNativeTorusCornerReplay.replay (next := restrictScope (scope before) face)
    original move (SignatureNativeTorusCornerReplay.restrictPrefix original face) converts side

/-- Rechecking the chosen global source uses its actual retained J
    operands and opened motive on any original CCHM face. -/
def globalRechecks : Rechecks (globalSource before converts side) where
  read face := (atFace before converts side face).shifted
  chart face := by
    let reads := atFace before converts side face
    have isSame := checked_unique reads.original (globalSource before converts side)
    exact isSame ▸ reads.chart

/-- The other presentation chooses a different checked common
    spelling. It normalizes its corners to the positive application,
    rather than to the globally chosen direct J. -/
def applicationNormalizer (face : Guard (scope before).base) :
    Witness host (scope before) before.loopCode (SignatureNativeTorusProjectionCorner.applied before side) (composite side) face :=
  let reads := SignatureNativeTorusProjectionCorner.compare before face converts side
  ⟨reads.application, reads.direct, reads.recheckedApplication,
    ⟨rfl, reads.cornerNames.trans reads.applicationChart.observed⟩,
    ⟨rfl, reads.cornerNames.trans reads.directChart.observed⟩⟩

end Contextual

section Example

open SignatureNativeCompiledBoundaryRefinementExample
  (clocks full target coarse fine firstRoot secondRoot coarseRule)
open SignatureNativeCheckedTorus (equalityHost prefixRead)

private abbrev torus := prefixRead (Scope.empty clocks) equalityHost
private abbrev directNormalizer := SignatureNativeTorusProjectionCorner.normalize torus (fun _ => rfl) false
private abbrev oppositeNormalizer := applicationNormalizer torus (fun _ => rfl) false

private theorem coarseSpelling : ∀ i, Spelling (first := firstRoot) (next := secondRoot) (coarse i).written :=
  fun _ => .inl rfl

private theorem reverseSpelling : ∀ i, Spelling (first := secondRoot) (next := firstRoot) (fine i).written
  | false => .inl rfl
  | true => .inr rfl

private theorem coarseCover : Cover full (fun i => (coarse i).face) :=
  ⟨fun _ => ⟨fun active => ⟨PUnit.unit, active⟩, fun ⟨_, active⟩ => active⟩⟩

private theorem fineCover : Cover full (fun i => (fine i).face) := ⟨fun _ => by
  constructor
  · rintro (left | right)
    · exact ⟨false, left⟩
    · exact ⟨true, right⟩
  · rintro ⟨i, found⟩
    cases i
    · exact .inl found
    · exact .inr found⟩

/-- The independent coarse system rechecks its corners by writing
    the direct J expression. -/
def coarseSystem := computed directNormalizer coarse coarseSpelling coarseCover

/-- The independent fine system uses the actual positive application
    as its common checked corner source, on its two constituent faces. -/
def fineSystem := computed oppositeNormalizer fine reverseSpelling fineCover

/-- These are different actual chosen common roots inside the two
    presentations, rather than a shared normalization certificate. -/
theorem chosen_corner_roots_differ :
    ((coarseSystem.corners PUnit.unit PUnit.unit).replay PUnit.unit).written ≠
      ((fineSystem.corners false true).replay PUnit.unit).written :=
  (SignatureNativeTorusProjectionCorner.different_roots torus false).symm

private abbrev actualScope := SignatureNativeTorusProjectionCorner.scope torus

private def chosen : Checked equalityHost actualScope firstRoot target.code.name :=
  globalSource torus (fun _ => rfl) false

private def referenceRechecks : Rechecks chosen := globalRechecks torus (fun _ => rfl) false

private theorem coarseMatches (i : PUnit.{1}) : FaceAgreement (target := target) chosen (coarse i) :=
  same_source (target := target) chosen (coarse i) rfl

private theorem fineMatches (i : Bool) : FaceAgreement (target := target) chosen (fine i) := by
  cases i
  · let related := SignatureNativeTorusProjectionCorner.compare torus full (fun _ => rfl) false
    let direct : Checked equalityHost actualScope firstRoot target.code.name := related.direct
    let applied : Checked equalityHost actualScope secondRoot target.code.name := related.application
    have equality := checked_unique chosen direct
    have observation : observeMember chosen.member = observeMember applied.member :=
      (congrArg (fun (member : SignatureSurface.MemberAt target.code.name) => observeMember member) equality).trans
        related.originalNames.symm
    intro d point active
    exact checked_comparison (target := target) chosen (fine false) applied observation point active
  · exact same_source (target := target) chosen (fine true) rfl

/-- The two independent compilers share the checked global J after
    applying each actual face condition. This determines all cross replays. -/
def crossChecks : Cross coarseSystem fineSystem :=
  cross (target := target) (full := full) chosen coarseSystem fineSystem referenceRechecks coarseMatches fineMatches

/-- The two actual native outputs agree although both their finite
    subdivisions and their chosen corner rechecks differ. -/
theorem rules_equal : coarseRule = fineSystem.rule := rule_eq coarseSystem fineSystem crossChecks

theorem strict_models_equal : SignatureNativePrefixGuardedEndpoints.category coarseRule =
    SignatureNativePrefixGuardedEndpoints.category fineSystem.rule :=
  congrArg SignatureNativePrefixGuardedEndpoints.category rules_equal

end Example
end
end NatCubical.Glue.Sections.SignatureNativeIndependentBoundaryRechecks
