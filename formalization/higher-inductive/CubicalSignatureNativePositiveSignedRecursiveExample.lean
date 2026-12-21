import CubicalSignatureNativeIdentityApplicationGuard
import CubicalSignatureNativeUnannotatedSignedRecursiveExample

namespace NatCubical.Glue.Sections.SignatureNativePositiveSignedRecursiveExample

open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureSurface (MemberAt)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeUnannotatedSignedRecursiveExample
  (originalUniverse originalScope originalDomain originalDomain_read originalModel signedProbe)
open SignatureNativeForwardedBinderChartExample (externalRead terminalRead initialChart)
open SignatureNativeFreshVariableGuardCompiler (Label actual_code actual_index arityAt signedGuard)
open SignatureNativeWrittenBinderCharts (externalChart)
open SignatureNativeWrittenApplicationCharts (fresh)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativeIdentityApplicationGuard (retainedScope siteWithFunction positiveValue generated rule compiled)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativePrefixCheckedEndpointBoundaries (cover)
open SignatureNativeCompiledAttachmentTower (rawBoundary rawInclusion)
open SignatureNativeIndexedCompiledTower (originalCell reads_original_boundary)
open SignatureNativePrefixSignedClockSystems (single_holds)

noncomputable section

private abbrev prior := SignatureNativeMixedPrefixes.Prefix.native SignatureNativePathInputRule.Clock.{0}
private abbrev opened := externalRead originalUniverse originalDomain
private abbrev code := terminalRead originalUniverse originalDomain
private abbrev operand := Member.fresh opened
private abbrev arity := arityAt originalUniverse originalDomain originalDomain_read originalModel

private def selected : MemberAt code.code.name := actual_code originalUniverse originalDomain ▸ operand.member

private theorem selected_read : host.identity.member operand.member = some selected :=
  (host.identity.member_eq_some _ _).mpr ⟨actual_code originalUniverse originalDomain, rfl⟩

private theorem operand_index (model : prior.models.Obj) : operand.index.map model = code.index.map model := by
  have named := congrArg (fun move => move.map model) (actual_index originalUniverse originalDomain)
  have original : (SignatureNativeFreshVariableGuardCompiler.valueAt originalUniverse originalDomain).index.map model =
      operand.index.map model :=
    congrArg (operand.native.map model).thenMap ((native prior.paths).backward_over model)
  exact original.symm.trans named

private abbrev oldChart := externalChart (initialChart originalUniverse originalModel) originalDomain
private abbrev rawOperand := fresh originalModel opened oldChart

private theorem conversion : host.identity.converts code.code.name code.code.name := rfl

abbrev written : RawTerm := .positiveApply (.variable 0) (.variable 1)

/-- The original unannotated application calls the retained identity
    function on the actual recursive variable. -/
theorem application_checked :
    RawTerm.elaborate host (retainedScope code.code) written =
      some (positiveValue code operand selected selected_read operand_index).lexical :=
  (positiveValue code operand selected selected_read operand_index).checked

private abbrev guards (label : Label.{0}) := [signedGuard
  (scope := originalScope) originalDomain (Map.identityMap _) label]

abbrev rules (label : Label.{0}) := rule code operand selected selected_read operand_index conversion (guards label)

def specs (label : Label.{0}) := generated code operand selected selected_read operand_index originalModel arity
  rawOperand conversion (guards label)

theorem supported (label : Label.{0}) : Supported Unit (specs label).arity :=
  ⟨⟨True.intro, True.intro, True.intro⟩, True.intro, True.intro⟩

/-- Marked initiality for the actual positive application at the two
    original guarded rules, with its generated raw arity support. -/
def initial (test : Tests.{0}) := SignatureNativeIndexedCompiledInitiality.testInitial rules originalModel specs supported test

private abbrev actual (label : Label.{0}) := compiled code operand selected selected_read operand_index conversion (guards label)

private def face (label : Label.{0}) : Fin (actual label).checked.length :=
  ⟨0, by
    rw [(actual label).origins.length]
    change 0 < 1
    decide⟩

/-- Both actual compiled labels retain their original signed guard and
    the original non-variable application spelling. -/
theorem original (label : Label.{0}) :
    ((actual label).checked.get (face label)).face = signedGuard (scope := originalScope) originalDomain (Map.identityMap _) label ∧
    ((actual label).checked.get (face label)).written = written := by
  have got := (actual label).original (face label)
  exact got

private abbrev argumentAt (label : Label.{0}) : ((siteWithFunction code).input.space originalModel).At 0 :=
  signedProbe label.down

private theorem active (label : Label.{0}) :
    ((actual label).checked.get (face label)).face.Holds
      (((siteWithFunction code).parameter.map originalModel).apply (argumentAt label)) := by
  rw [(original label).1]
  exact (single_holds.{0} label.down _).mpr rfl

private abbrev originalProbe (label : Label.{0}) :=
  ((enter (siteWithFunction code).parameter (cover (actual label).checked) (face label)).map originalModel).apply
    ⟨argumentAt label, active label⟩

private abbrev theories := SignatureNativeIndexedGeneratedTower.theories rules specs
private abbrev charts := SignatureNativeIndexedGeneratedTower.charts rules specs
private abbrev full := SignatureNativeIndexedGeneratedTower.completedStage rules specs supported
private abbrev free := SignatureNativeIndexedCompiledInitiality.free rules originalModel theories charts full

/-- Under both inhabited signed guards, the completed cell reads the
    original checked application after its actual interpreted operands. -/
theorem reads_signed_application (label : Label.{0}) :
    free.attachment.val.apply ((originalCell rules originalModel label).val.apply
      ((rawInclusion (rules label) originalModel).val.apply (originalProbe label))) =
      free.seed.val.apply (((positiveValue code operand selected selected_read operand_index).native.map originalModel).apply
        (argumentAt label)) := by
  have glues := congrArg (fun map => free.attachment.val.apply (map.apply (originalProbe label)))
    (reads_original_boundary rules originalModel label)
  have seed := congrArg (fun move => move.val.apply ((rawBoundary (rules label) originalModel).val.apply (originalProbe label)))
    free.readsSeed
  have faceRead := congrArg (fun map => (map.map originalModel).apply ⟨argumentAt label, active label⟩)
    (SignatureNativeIdentityApplicationGuard.reads_value code operand selected selected_read operand_index conversion
      (guards label) (face label))
  exact glues.trans (seed.trans (congrArg free.seed.val.apply faceRead))

end
end NatCubical.Glue.Sections.SignatureNativePositiveSignedRecursiveExample
