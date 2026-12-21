import CubicalSignatureNativeLocalBoundaryPresentation
import CubicalSignatureNativeCompiledBoundaryRefinementExample
import CubicalSignatureNativeCompiledGuardedAttachments

namespace NatCubical.Glue.Sections.SignatureNativeLocalTorusBoundaryExample

open SignatureSurface (MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureNativeCheckedTorus (equalityHost prefixRead)
open SignatureNativeCompiledBoundaryRefinementExample (clocks full target motion fine fineRule firstRoot secondRoot site)
open SignatureNativePrefixResolutionDescent (Guard Cover enter)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedCellAttachment (includeGuard oldLeg newLeg)
open SignatureNativeCompiledGuardedAttachments (compiled_face_cell)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck cornerFace)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativeGlobalCrossReplay (Rechecks)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureNativeLocalBoundaryPresentation (CornerEquality corner_of_observation generate)

noncomputable section

private abbrev torus := prefixRead (Scope.empty clocks) equalityHost
private abbrev actualScope := SignatureNativeTorusProjectionCorner.scope torus

private def checkedPair (face : Guard actualScope.base) :
    SignatureNativeTorusProjectionCorner.Compared torus face false :=
  SignatureNativeTorusProjectionCorner.compare torus face (fun _ => rfl) false

private theorem sameRead {written : RawTerm} (first next : Checked equalityHost actualScope written target.code.name) :
    observeMember first.member = observeMember next.member := by
  have read := Option.some.inj (first.checked.symm.trans next.checked)
  have core := Option.some.inj (first.erased.symm.trans ((congrArg Value.eraseCore read).trans next.erased))
  exact congrArg observeMember (eq_of_heq (Synthesized.member.inj core).2)

private def applicationRead (face : Guard actualScope.base) :
    Checked equalityHost (restrictScope actualScope face) secondRoot ((lexicalMap actualScope face).thenMap target.code.name) :=
  (checkedPair face).recheckedApplication

private def directRead (face : Guard actualScope.base) :
    Checked equalityHost (restrictScope actualScope face) firstRoot ((lexicalMap actualScope face).thenMap target.code.name) :=
  (checkedPair face).recheckedDirect

private def appliedOriginal : Checked equalityHost actualScope secondRoot target.code.name :=
  FaceCheck.originalRead (fine false)

private def directOriginal : Checked equalityHost actualScope firstRoot target.code.name :=
  FaceCheck.originalRead (fine true)

set_option maxHeartbeats 800000 in
private theorem applicationChart (face : Guard actualScope.base) :
    MemberChart (lexicalMap actualScope face) appliedOriginal.member (applicationRead face).member := by
  let pair := checkedPair face
  have original := sameRead (written := secondRoot) pair.application appliedOriginal
  have checked : observeMember (applicationRead face).member =
      (lexicalMap actualScope face).thenMap (observeMember pair.application.member) :=
    pair.cornerNames.trans pair.applicationChart.observed
  exact ⟨rfl, checked.trans (congrArg (lexicalMap actualScope face).thenMap original)⟩

private theorem directChart (face : Guard actualScope.base) :
    MemberChart (lexicalMap actualScope face) directOriginal.member (directRead face).member := by
  let pair := checkedPair face
  have original := sameRead (written := firstRoot) pair.direct directOriginal
  exact ⟨rfl, pair.directChart.observed.trans (congrArg (lexicalMap actualScope face).thenMap original)⟩

/-- Both actual original clauses keep their own written term under
    restriction, including the positive application's original root. -/
def independentRechecks : ∀ i, Rechecks (FaceCheck.originalRead (fine i))
  | false => ⟨applicationRead, applicationChart⟩
  | true => ⟨directRead, directChart⟩

/-- The two separately rechecked actual members agree at the literal
    mixed face by the native positive cut at that face. -/
theorem pairsAgree : ∀ i j, CornerEquality fine independentRechecks i j
  | false, false => rfl
  | true, true => rfl
  | false, true => corner_of_observation fine independentRechecks false true
    (checkedPair (cornerFace fine false true)).cornerNames
  | true, false => corner_of_observation fine independentRechecks true false
    (checkedPair (cornerFace fine true false)).cornerNames.symm

private theorem cover : Cover full (fun i => (fine i).face) := ⟨fun _ => by
  constructor
  · rintro (left | right)
    · exact ⟨false, left⟩
    · exact ⟨true, right⟩
  · rintro ⟨i, found⟩
    cases i
    · exact .inl found
    · exact .inr found⟩

def actual : Presentation (motion := motion) target full Bool :=
  generate fine independentRechecks full cover pairsAgree

/-- The two ordered mixed corners keep different original raw roots.
    Only the two independent original recheckers determine the local reads. -/
theorem cornerSpelling_differs :
    ((actual.corners false true).replay PUnit.unit).written ≠ ((actual.corners true false).replay PUnit.unit).written :=
  SignatureNativeTorusProjectionCorner.different_roots torus false

theorem rule_eq_original : actual.rule = fineRule := rfl

/-- At either originally written face, the new cell of the actual
    local attachment reads that clause's native value on the old seed. -/
theorem reads_both_written_faces (X : (Prefix.native clocks).models.Obj) (i : Bool) :
    ((((enter site.parameter actual.cover i).map X).thenMap (includeGuard actual.rule X)).thenMap (newLeg actual.rule X)) =
      (((actual.clauses i).read.native.map X).thenMap (oldLeg actual.rule X)) :=
  compiled_face_cell actual X i

end
end NatCubical.Glue.Sections.SignatureNativeLocalTorusBoundaryExample
