import CubicalSignatureNativeLocalizedJReflexivity
import CubicalSignatureNativeUniqueMemberFillers
import CubicalSignatureNativeRawGuardedBoundaryFrontend
import CubicalSignatureNativeRawReflexivity

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedJReflexivityBoundary

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativeRawMemberElimination.Eliminate (ResultLaws)
open SignatureNativePrefixCheckedEndpointBoundaries (Clause cover)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativeRawGuardedBoundaryFrontend (WrittenFace AtFace formedTarget Compiled)
open SignatureNativePrefixNativePullbackDisplays (meaningPullback)
open SignatureNativeRawMemberProof (selectedEndpoint)
open SignatureNativePrefixNativeResolvedCall (chosen)
open SignatureBasedSourceReindex (kernelMember kernel_output)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  {annotation : RawTerm} (written : CheckedRefl earlier annotation)
  (strict : ResultLaws type earlier.start earlier.prepared earlier.call earlier.represented)

private abbrev call := RawTerm.memberJ domain first motive method last proof
private abbrev boundaryTerm := RawTerm.memberRefl annotation
  (call (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof))

private abbrev strictJ := SignatureNativeRawMemberElimination.Eliminate.compile type earlier.start earlier.prepared earlier.call
  earlier.represented strict

private theorem code_agrees : (strictJ earlier strict).code = written.code.name := by
  have converted := written.selected
  unfold Host.atMember at converted
  change (some earlier.call.result.output).bind _ = _ at converted
  rw [kernel_output] at converted
  exact host.identity.sound ((host.identity.member_exists (kernelMember earlier.call.result)).mp ⟨written.point, converted⟩)

/-- The written annotation is interpreted at the emitted member's actual
    index. Its classifier equation follows from the same conversion used
    by the original reflexivity checker. -/
def readAnnotation : CodeRead host site annotation where
  code := written.code
  checked := written.checked
  index := (strictJ earlier strict).index
  agrees X := (congrArg (site.chart X).thenMap (code_agrees earlier written strict).symm).trans
    ((strictJ earlier strict).reads_code X)

private abbrev annotationMeaning := SignatureNativePrefixNativePullbackDisplays.meaning
  site (readAnnotation earlier written strict).code (readAnnotation earlier written strict).checked
  (readAnnotation earlier written strict).index (readAnnotation earlier written strict).agrees

private abbrev annotationDisplay := meaningPullback
  site (readAnnotation earlier written strict).code (readAnnotation earlier written strict).checked
  (readAnnotation earlier written strict).index (readAnnotation earlier written strict).agrees

private abbrev point :=
  selectedEndpoint (readAnnotation earlier written strict)
    ((strictJ earlier strict).endpoint (readAnnotation earlier written strict) written.selected (fun _ => rfl))

private abbrev reflexivity := SignatureNativeRawReflexivity.interpreted
  (annotationMeaning earlier written strict) (annotationDisplay earlier written strict).motion (point earlier written strict)

private abbrev declared := SignatureNativeRawReflexivity.output
  (annotationMeaning earlier written strict) (annotationDisplay earlier written strict).motion (point earlier written strict)

abbrev declaredMotion := (declared earlier written strict).tree.motions (declared earlier written strict).leaves

abbrev target := formedTarget (declared earlier written strict).tree.evaluate

/-- The actual constructor result code is the written identity on the
    two copies of the original accepted J term. -/
theorem declared_checks :
    RawTerm.code host scope (.memberIdentity annotation
      (call (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof))
      (call (domain := domain) (first := first) (motive := motive) (method := method) (last := last) (proof := proof))) =
      some (target earlier written strict).code :=
  (target earlier written strict).checked

variable (face : Guard scope.base)

private abbrev inclusion := guardInclusion site.input site.parameter face

abbrev writtenFace : WrittenFace scope.base :=
  ⟨face, boundaryTerm (domain := domain) (first := first) (motive := motive) (method := method)
    (last := last) (proof := proof) (annotation := annotation)⟩

/-- Compile the reflexivity section on the actual written guard. The
    original lexical scope is also the scope of the boundary expression. -/
def faceInput :
    AtFace (motion := declaredMotion earlier written strict) (target earlier written strict)
      (writtenFace (domain := domain) (first := first) (motive := motive) (method := method)
        (last := last) (proof := proof) (annotation := annotation) face) :=
  SignatureNativeRawGuardedBoundaryFrontend.sectionOnFace (declared earlier written strict).tree.evaluate (declaredMotion earlier written strict) face
    (reflexivity earlier written strict).value (reflexivity earlier written strict).sectionAt

abbrev faceRead := (faceInput earlier written strict face).read

theorem face_lexical :
    (faceRead earlier written strict face).lexical = SignatureNativeLocalizedJReflexivity.output earlier written := rfl

theorem face_index :
    (faceRead earlier written strict face).index = (inclusion (site := site) face).thenMap (target earlier written strict).index :=
  (faceInput earlier written strict face).index

variable (admitted : host.identity.converts (target earlier written strict).code.name (target earlier written strict).code.name)

def clause : Clause (target earlier written strict) (declaredMotion earlier written strict) :=
  Clause.ofRead face (faceRead earlier written strict face) admitted (face_index earlier written strict face)

private abbrev writtenFaces := [writtenFace (domain := domain) (first := first) (motive := motive)
  (method := method) (last := last) (proof := proof) (annotation := annotation) face]

def lookup : SignatureNativeRawGuardedBoundaryFrontend.FaceResolver (motion := declaredMotion earlier written strict) (target earlier written strict) := by
  classical
  exact fun source => if same : source = writtenFace (domain := domain) (first := first) (motive := motive)
      (method := method) (last := last) (proof := proof) (annotation := annotation) face then
    some (same.symm ▸ faceInput earlier written strict face)
  else none

/-- A genuinely written singleton boundary needs no extra corner
    evidence. The declared code, read, and index are already determined. -/
def compiled : Compiled (motion := declaredMotion earlier written strict) (target earlier written strict)
    (writtenFaces (domain := domain) (first := first) (motive := motive) (method := method)
      (last := last) (proof := proof) (annotation := annotation) face) where
  checked := [clause earlier written strict face admitted]
  origins := .cons ⟨rfl, rfl⟩ .nil
  overlap := .cons (by simp) .nil

theorem compile_replays :
    SignatureNativeRawGuardedBoundaryFrontend.compile (target earlier written strict)
      (lookup earlier written strict face) (fun _ _ => none)
      (writtenFaces (domain := domain) (first := first) (motive := motive) (method := method)
        (last := last) (proof := proof) (annotation := annotation) face) =
      some (compiled earlier written strict face admitted) := by
  apply SignatureNativeRawGuardedBoundaryFrontend.compile_replays
  · simp [SignatureNativeRawGuardedBoundaryFrontend.checkFaces, lookup, writtenFaces]
    rw [SignatureNativeRawGuardedBoundaryFrontend.checkFace_replays (target earlier written strict)
      _ (faceInput earlier written strict face) admitted]
    rfl
  · exact .cons (by simp) .nil

/-- The original strict guarded declaration reads the same native
    boundary returned by the raw finite face checker. -/
def boundary :=
  SignatureNativeRawGuardedBoundaryFrontend.boundary (declared earlier written strict).tree.evaluate
    (declaredMotion earlier written strict) (compiled earlier written strict face admitted)

theorem boundary_rule :
    (boundary earlier written strict face admitted).rule = (compiled earlier written strict face admitted).native := rfl

private abbrev slot : Fin (compiled earlier written strict face admitted).checked.length := ⟨0, Nat.zero_lt_succ _⟩

/-- The compiler's finite union retains the original written guard. -/
theorem guard_holds {d : Nat} (point : scope.base.At d) :
    (compiled earlier written strict face admitted).native.face.Holds point ↔ face.Holds point := by
  refine (cover (compiled earlier written strict face admitted).checked).visible point |>.trans ?_
  constructor
  · rintro ⟨position, active⟩
    have beforeOne : position.val < 1 := position.isLt
    have same : position = slot earlier written strict face admitted :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ beforeOne))
    rw [same] at active
    exact active
  · intro active
    exact ⟨slot earlier written strict face admitted, active⟩

theorem boundary_reads :
    (enter site.parameter (cover (compiled earlier written strict face admitted).checked) (slot earlier written strict face admitted)).thenMap
      (compiled earlier written strict face admitted).native.boundary = (faceRead earlier written strict face).native :=
  (compiled earlier written strict face admitted).reads (slot earlier written strict face admitted)

/-- The compiled guarded rule reads the whole original checked
    reflexivity proof over the original lexical site. -/
theorem boundary_observes (X : P.models.Obj) :
    (((enter site.parameter (cover (compiled earlier written strict face admitted).checked)
      (slot earlier written strict face admitted)).thenMap (compiled earlier written strict face admitted).native.boundary).map X).thenMap
      (Russell.classifyTotal ((declared earlier written strict).tree.evaluate.endpoint.family X)).value =
    ((onFace site face).chart X).thenMap (observeMember (SignatureNativeLocalizedJReflexivity.member earlier written)) := by
  have reads := congrArg (fun map => (map.map X).thenMap (Russell.classifyTotal ((declared earlier written strict).tree.evaluate.endpoint.family X)).value)
    (boundary_reads earlier written strict face admitted)
  exact reads.trans ((faceRead earlier written strict face).observes X).symm

/-- Unique relative whole lifts in the earlier carrier suffice to
    obtain the strict branch from the checked localized computation. -/
theorem strictOfCarrier
    (unique : SignatureNativeUniqueMemberFillers.UniqueLower (SignatureNativePrefixExpressions.projection P.paths)) :
    ResultLaws type earlier.start earlier.prepared earlier.call earlier.represented :=
  SignatureNativeUniqueMemberFillers.resultLaws_of_carrier
    type earlier.start earlier.prepared earlier.call earlier.represented unique

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedJReflexivityBoundary
