import CubicalSignatureNativeNestedRetainedGuard
import CubicalSignatureNativeUnannotatedSignedRecursiveExample

namespace NatCubical.Glue.Sections.SignatureNativeNestedSignedRecursiveExample

open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeUnannotatedSignedRecursiveExample
  (originalUniverse originalScope originalDomain originalDomain_read originalModel signedProbe)
open SignatureNativeForwardedBinderChartExample (externalRead terminalRead initialChart)
open SignatureNativeFreshVariableGuardCompiler (Label actual_code actual_index arityAt signedGuard)
open SignatureNativeWrittenBinderCharts (externalChart)
open SignatureNativeWrittenApplicationCharts (fresh nativeRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativeIdentityApplicationGuard (retainedScope siteWithFunction)
open SignatureNativeNestedRetainedGuard (Operand start compile compile_spine spine spineOperand generated rule compiled)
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
private abbrev argument := Member.fresh opened
private abbrev arity := arityAt originalUniverse originalDomain originalDomain_read originalModel

private theorem argument_index (model : prior.models.Obj) : argument.index.map model = code.index.map model := by
  have named := congrArg (fun move => move.map model) (actual_index originalUniverse originalDomain)
  have original : (SignatureNativeFreshVariableGuardCompiler.valueAt originalUniverse originalDomain).index.map model =
      argument.index.map model :=
    congrArg (argument.native.map model).thenMap ((native prior.paths).backward_over model)
  exact original.symm.trans named

private abbrev oldChart := externalChart (initialChart originalUniverse originalModel) originalDomain
private abbrev rawArgument := fresh originalModel opened oldChart
private theorem conversion : host.identity.converts code.code.name code.code.name := rfl

private def base : Operand code originalModel arity (.variable 1) :=
  start argument (actual_code originalUniverse originalDomain) argument_index rawArgument

private def depth (label : Label.{0}) : Nat := if label.down then 3 else 2

/-- At the two original labels the written guard is, respectively,
    two and three nested calls of the actual retained function. -/
abbrev written (label : Label.{0}) : RawTerm := spine 0 (depth label)

theorem written_lower : written ⟨false⟩ =
    .positiveApply (.variable 0) (.positiveApply (.variable 0) (.variable 1)) := rfl

theorem written_upper : written ⟨true⟩ =
    .positiveApply (.variable 0) (.positiveApply (.variable 0) (.positiveApply (.variable 0) (.variable 1))) := rfl

private def actual (label : Label.{0}) : Operand code originalModel arity (written label) :=
  spineOperand base conversion (depth label)

/-- The recursive reader starts at the original raw syntax, without
    being supplied any intermediate application value. -/
theorem compiler_checked (label : Label.{0}) :
    compile base conversion (written label) = some (actual label) := compile_spine base conversion (depth label)

/-- The original unannotated checker accepts the same complete term at
    the original retained-function scope at both labels. -/
theorem application_checked (label : Label.{0}) :
    RawTerm.elaborate host (retainedScope code.code) (written label) = some (actual label).read.lexical :=
  (actual label).read.checked

private abbrev guards (label : Label.{0}) := [signedGuard
  (scope := originalScope) originalDomain (Map.identityMap _) label]

abbrev rules (label : Label.{0}) := rule (actual label) conversion (guards label)

def specs (label : Label.{0}) := generated (actual label) conversion (guards label)

theorem supported (label : Label.{0}) : Supported Unit (specs label).arity :=
  ⟨⟨True.intro, True.intro, True.intro⟩, True.intro, True.intro⟩

/-- The two distinct original nested terms give an initial object at
    the chosen carrier tests through the actual supported completion. -/
def initial (test : Tests.{0}) := SignatureNativeIndexedCompiledInitiality.testInitial rules originalModel specs supported test

private abbrev accepted (label : Label.{0}) := compiled (actual label) conversion (guards label)

private def face (label : Label.{0}) : Fin (accepted label).checked.length :=
  ⟨0, by
    rw [(accepted label).origins.length]
    change 0 < 1
    decide⟩

theorem original (label : Label.{0}) :
    ((accepted label).checked.get (face label)).face = signedGuard (scope := originalScope) originalDomain (Map.identityMap _) label ∧
    ((accepted label).checked.get (face label)).written = written label :=
  (accepted label).original (face label)

private abbrev argumentAt (label : Label.{0}) : ((siteWithFunction code).input.space originalModel).At 0 :=
  signedProbe label.down

private theorem active (label : Label.{0}) :
    ((accepted label).checked.get (face label)).face.Holds
      (((siteWithFunction code).parameter.map originalModel).apply (argumentAt label)) := by
  rw [(original label).1]
  exact (single_holds.{0} label.down _).mpr rfl

private abbrev originalProbe (label : Label.{0}) :=
  ((enter (siteWithFunction code).parameter (cover (accepted label).checked) (face label)).map originalModel).apply
    ⟨argumentAt label, active label⟩

private abbrev theories := SignatureNativeIndexedGeneratedTower.theories rules specs
private abbrev charts := SignatureNativeIndexedGeneratedTower.charts rules specs
private abbrev full := SignatureNativeIndexedGeneratedTower.completedStage rules specs supported
private abbrev free := SignatureNativeIndexedCompiledInitiality.free rules originalModel theories charts full

/-- Both inhabited signed guard cells read the entire original nested
    native term, including the actual intermediate operand checks. -/
theorem reads_signed_application (label : Label.{0}) :
    free.attachment.val.apply ((originalCell rules originalModel label).val.apply
      ((rawInclusion (rules label) originalModel).val.apply (originalProbe label))) =
      free.seed.val.apply (((nativeRead (actual label).read).native.map originalModel).apply
        (argumentAt label)) := by
  have glues := congrArg (fun map => free.attachment.val.apply (map.apply (originalProbe label)))
    (reads_original_boundary rules originalModel label)
  have seed := congrArg (fun move => move.val.apply ((rawBoundary (rules label) originalModel).val.apply (originalProbe label)))
    free.readsSeed
  have faceRead := congrArg (fun map => (map.map originalModel).apply ⟨argumentAt label, active label⟩)
    (SignatureNativeNestedRetainedGuard.reads_value (actual label) conversion (guards label) (face label))
  exact glues.trans (seed.trans (congrArg free.seed.val.apply faceRead))

end
end NatCubical.Glue.Sections.SignatureNativeNestedSignedRecursiveExample
