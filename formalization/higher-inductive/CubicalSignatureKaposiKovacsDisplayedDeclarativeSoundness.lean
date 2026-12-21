import CubicalSignatureKaposiKovacsDisplayedScopedApplications
import CubicalSignatureKaposiKovacsDeclarativeTelescope

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDeclarativeSoundness

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (LargePathAt Term)
open ConstructorIdentityIntegration (NamedLine)
open SignatureKaposiKovacsSyntax (Host RawTerm Scope)
open SignatureKaposiKovacsDeclarativeApplications (MemberView)
open SignatureKaposiKovacsDeclarativeFormations (CodeView)
open SignatureKaposiKovacsDeclarativeIdentityRules (PathView)
open SignatureKaposiKovacsDeclarativeProvenance (Derives elaborate_iff)
open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives code_iff)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedCodePathField (DeclaredPath)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedScopedEvaluation (readback_elaborates)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {source : RawTerm}

theorem code_derives (code : CheckedCode host over source) :
    ∃ value, Derives host scope source value ∧ CodeView value code.code :=
  code_iff.mp code.checked

theorem decoded_derives (code : CheckedCode host over source) :
    TypeDerives host scope (.decode source) (.decoded code.code) := by
  obtain ⟨_, typed, atCode⟩ := code_derives code
  exact .decoded typed atCode

theorem codeIdentity_derives {first next : RawTerm} (lower : CheckedCode host over first)
    (upper : CheckedCode host over next) :
    TypeDerives host scope (.codeIdentity first next) (.codeIdentity lower.code upper.code) := by
  obtain ⟨_, lowerTyped, lowerCode⟩ := code_derives lower
  obtain ⟨_, upperTyped, upperCode⟩ := code_derives upper
  exact .codeIdentity lowerTyped lowerCode upperTyped upperCode

/-- The exact chosen lexical value and its full member over the exact
    ordinary code both survive readback. -/
theorem member_derives (reading : Reading host over source) :
    Derives host scope source reading.lexical ∧
      MemberView reading.lexical reading.ordinaryCode reading.ordinaryMember :=
  ⟨elaborate_iff.mp reading.checked, MemberView.exact.mpr reading.erases⟩

/-- The large native proof of a displayed path is the section determined
    by its entire stored line. -/
def pathProof (path : DeclaredPath (host := host) (over := over) source) :
    LargePathAt path.native.codeIdentity :=
  ⟨Term.named path.native.codeProof, fun _ => rfl⟩

private theorem namedLine_eq {Γ : Context.{u}} {first next : NamedLine Γ russellUniverse.{u}}
    (value : @first.value = @next.value) (endpoint : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases value
  cases endpoint
  rfl

/-- The reconstructed proof names the original whole cube and both
    endpoint maps, including their dependency on the parameter. -/
theorem pathProof_line (path : DeclaredPath (host := host) (over := over) source) :
    SignatureLexical.largeLine path.native.codeIdentity (pathProof path) = path.native := by
  apply namedLine_eq
  · rfl
  · funext side
    cases side <;> rfl

theorem path_derives (path : DeclaredPath (host := host) (over := over) source) :
    ∃ value, Derives host scope source value ∧ PathView value path.native.codeIdentity (pathProof path) := by
  obtain ⟨value, checked, erased⟩ := Option.bind_eq_some_iff.mp path.checked
  exact ⟨value, elaborate_iff.mp checked, PathView.exact.mpr erased⟩

/-- Forgetting the displayed witness in each signed face gives the
    corresponding endpoint of the reconstructed ordinary proof. -/
theorem path_face_native (path : DeclaredPath (host := host) (over := over) source)
    {d : Nat} (point : P.At d) (side : Bool) :
    ((path.face side).apply point).1 = (path.native.endpoint side).apply (over.apply point) := by
  calc
    _ = russellUniverse.restrict (path.cube point).1 (CubeSub.close side) :=
      (congrArg (fun value => value.1) (path.atFace point side)).symm
    _ = _ := (congrArg (fun cube => russellUniverse.restrict cube (CubeSub.close side)) (path.nativeCube point)).trans
      (path.native.end_at (over.apply point) side)

/-- Every displayed readback, including a partially applied
    cursor, exposes a native derivation for the original written term. -/
theorem readback_derives (readback : Readback host over source) :
    ∃ value, Derives host scope source value := by
  obtain ⟨value, checked⟩ := readback_elaborates readback
  exact ⟨value, elaborate_iff.mp checked⟩

theorem asCode_derives (readback : Readback host over source) {code : CheckedCode host over source}
    (_selected : readback.asCode = some code) :
    ∃ value, Derives host scope source value ∧ CodeView value code.code :=
  code_derives code

theorem asMember_derives (readback : Readback host over source) {member : Reading host over source}
    (_selected : readback.asMember = some member) :
    Derives host scope source member.lexical ∧
      MemberView member.lexical member.ordinaryCode member.ordinaryMember :=
  member_derives member

theorem asCodePath_derives (readback : Readback host over source)
    {path : DeclaredPath (host := host) (over := over) source} (_selected : readback.asCodePath = some path) :
    ∃ value, Derives host scope source value ∧ PathView value path.native.codeIdentity (pathProof path) :=
  path_derives path

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDeclarativeSoundness
