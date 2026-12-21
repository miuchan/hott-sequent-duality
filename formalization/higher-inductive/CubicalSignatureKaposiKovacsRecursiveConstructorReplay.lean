import CubicalSignatureKaposiKovacsRecursiveTermReplay
import CubicalSignatureNativeGlobalCrossReplay
import CubicalSignatureKaposiKovacsGuardScopeCharts
import CubicalSignatureNativeGeneratedBoundaryPresentation

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsRecursiveConstructorReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature checkSignature)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRawRenaming (term term_id signature finalAddresses)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks code_rechecks)
open SignatureKaposiKovacsRecursiveSignatureReplay (Rechecked signature_rechecks)
open SignatureKaposiKovacsMemberIdentityReplay (checkedMember_rechecks)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureLexicalChartReindex (MemberChart)
open SignatureFormedValueReplay (CoreChart)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativeGlobalCrossReplay (Rechecks FaceAgreement)
open SignatureKaposiKovacsGuardScopeCharts (restrictChange)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativeCompiledBoundaryComparison (Presentation)

universe u v

noncomputable section

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay source.identity target.identity) (external : Kernel source target Admits)
  (applications : ApplicationReads source target Admits)

include converts external applications in
/-- Replay an arbitrary written prefix, then recheck the constructor's
    actual result code and its checked term in the new terminal scope. -/
theorem declaration {old next finish : Scope.{u}} (move : ScopeChange old next) (admitted : Admits move.base)
    {declarations : RawSignature} (acceptedPrefix : checkSignature source old declarations = some finish)
    {result boundary : RawTerm} {code : SignatureSurface.Term finish.total russellUniverse.{u}}
    (acceptedCode : RawTerm.code source finish result = some code) {member : MemberAt code.name}
    (acceptedBoundary : (RawTerm.elaborate source finish boundary).bind (source.atMember code) = some member) :
    ∃ compiled : Rechecked target Admits finish next (signature move.rename.index declarations)
        (finalAddresses move.rename.index declarations),
      ∃ newCode, RawTerm.code target compiled.finish (term (finalAddresses move.rename.index declarations) result) = some newCode ∧
        ∃ newMember, (RawTerm.elaborate target compiled.finish (term (finalAddresses move.rename.index declarations) boundary)).bind
          (target.atMember newCode) = some newMember ∧ MemberChart compiled.move.rename.change member newMember := by
  obtain ⟨compiled⟩ := signature_rechecks external (code_rechecks converts external applications) declarations move admitted acceptedPrefix
  obtain ⟨newCode, codeAt, names⟩ := (rechecks converts external applications result compiled.move compiled.admitted).code
    code acceptedCode
  obtain ⟨newMember, newAt, chart⟩ := checkedMember_rechecks source target compiled.move.rename.change converts
    (rechecks converts external applications boundary compiled.move compiled.admitted).core names acceptedBoundary
  refine ⟨compiled, newCode, ?_, newMember, ?_, chart⟩
  · exact (congrArg (fun addresses => RawTerm.code target compiled.finish (term addresses result))
      compiled.addresses_eq).symm.trans codeAt
  · exact (congrArg (fun addresses => (RawTerm.elaborate target compiled.finish (term addresses boundary)).bind
      (target.atMember newCode)) compiled.addresses_eq).symm.trans newAt

include converts external applications in
private theorem rechecked_lexical {old next : Scope.{u}} {written : RawTerm} {code : Map old.total russellUniverse.{u}}
    (original : Checked source old written code) (move : ScopeChange old next) (admitted : Admits move.base) :
    ∃ moved : Checked target next (term move.rename.index written) (move.rename.change.thenMap code),
      MemberChart move.rename.change original.member moved.member := by
  obtain ⟨value, accepted, named⟩ := rechecks converts external applications written move admitted original.value original.checked
  obtain ⟨selected, erased, output⟩ := SignatureFormedValueReplay.coreReads.erase named
    (.member code original.member) original.erased
  cases output with
  | member chart =>
    cases chart.code_exact
    exact ⟨⟨value, accepted, _, erased⟩, chart⟩

section Guarded

variable {host : Host.{u}} (converts : ConversionReplay host.identity host.identity)
  (external : Kernel host host Admits) (applications : ApplicationReads host host Admits)
  {scope : Scope.{u}} {written : RawTerm} {code : Map scope.total russellUniverse.{u}}
  (original : Checked host scope written code)

/-- Generate the rechecks expected by the actual guarded boundary compiler
    from the recursive term theorem on the canonical original face scopes. -/
def boundaryRechecks
    (faces : ∀ face : Guard scope.base, Admits (inclusion face)) : Rechecks original := by
  have exists_recheck (face : Guard scope.base) :
      ∃ moved : Checked host (restrictScope scope face) written ((lexicalMap scope face).thenMap code),
        MemberChart (lexicalMap scope face) original.member moved.member := by
    obtain ⟨moved, compared⟩ := rechecked_lexical converts external applications original (restrictChange scope face) (faces face)
    have retag {newTerm : RawTerm} (syntaxEq : newTerm = written)
        (checked : Checked host (restrictScope scope face) newTerm ((lexicalMap scope face).thenMap code))
        (observed : MemberChart (lexicalMap scope face) original.member checked.member) :
        ∃ result : Checked host (restrictScope scope face) written ((lexicalMap scope face).thenMap code),
          MemberChart (lexicalMap scope face) original.member result.member := by
      subst newTerm
      exact ⟨checked, observed⟩
    exact retag (term_id written) moved compared
  exact ⟨fun face => Classical.choose (exists_recheck face), fun face => Classical.choose_spec (exists_recheck face)⟩

end Guarded

/-- Compile the actual native boundary from its checked clauses and
    common source. The recursive checker generates the face and corner
    evidence on the canonical restrictions. -/
def boundaryPresentation {host : Host.{u}} (converts : ConversionReplay host.identity host.identity)
    (external : Kernel host host Admits) (applications : ApplicationReads host host Admits)
    {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
    {scope : Scope.{u}} {site : Site P.paths scope} {declared written : RawTerm}
    {endpointTarget : Target entry host site declared} (original : Checked host scope written endpointTarget.code.name)
    (faces : ∀ face : Guard scope.base, Admits (inclusion face)) {I : Type v}
    (clauses : I → Clause endpointTarget motion) (full : Guard scope.base)
    (cover : Cover full (fun i => (clauses i).face)) (agrees : ∀ i, FaceAgreement original (clauses i)) :
    Presentation (motion := motion) endpointTarget full I :=
  SignatureNativeGeneratedBoundaryPresentation.generate original
    (boundaryRechecks converts external applications original faces) clauses full cover agrees

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsRecursiveConstructorReplay
