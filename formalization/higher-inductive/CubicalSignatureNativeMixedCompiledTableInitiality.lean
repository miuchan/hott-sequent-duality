import CubicalSignatureNativeMixedCompiledFiniteTables
import CubicalSignatureNativeIndexedCompiledInitiality
import CubicalSignatureNativePrefixTestArities
import CubicalSignatureNativeCountableTableSupport

namespace NatCubical.Glue.Sections.SignatureNativeMixedCompiledTableInitiality

open SignatureNativeCompiledBinaryTableExample (model vertex)
open SignatureNativeCompiledVerticalExample (stages)
open SignatureNativeMixedCompiledFiniteTables (Label Slots rules theories charts complete signedInput reads_boundary)
open SignatureNativeCompiledTableTower (Index entry)
open SignatureNativeCompiledFiniteTableTower (Discrete clock)
open SignatureNativePathInputRule (Clock)
open SignatureNativeCompiledAttachmentTower (rawSeed rawInclusion rawBoundary)
open SignatureNativePrefixGuardedRawTableRule (body slots)
open SignatureNativePrefixRawArityMonos (tableParameter)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeGeneratedCompiledTower (ArityChart guardIso)
open SignatureNativeIndexedGeneratedTower (GeneratedRule completedStage)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureNativeCountableTableSupport (Support project_probe_embeds project_relation_embeds)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open SignatureNativeIndexedCompiledTower (chart originalCell reads_original_boundary)
open SignatureNativeOrdinalCompletionComparison (Completion)
open SignatureNativePrefixTestArities (Tests)

noncomputable section

private def finished : Completion (chart rules model theories charts).stage where
  order := stages
  start := 0
  least cut := by
    cases cut with
    | zero => exact .inl rfl
    | succ cut => exact .inr (Nat.zero_lt_succ cut)
  final := complete

abbrev free := SignatureNativeIndexedCompiledInitiality.free rules model theories charts finished

/-- The existing compiled one-slot and two-slot rules share the actual
    completed indexed carrier and its marked initial model. -/
def testInitial (test : Tests.{0}) := SignatureNativeIndexedCompiledInitiality.localizedInitial
  rules model theories charts finished (fun {_ _} f => test.weak f.val.val)

/-- The two original signed boundaries of each labelled table read
    their actual earlier selected component after completion. -/
theorem reads_signed_cell (label : Label) (side : Bool) :
    free.attachment.val.apply ((originalCell rules model label).val.apply
      ((rawInclusion (rules label) model).val.apply (signedInput label side))) =
      free.seed.val.apply (vertex false) := by
  have original := congrArg (fun map => free.attachment.val.apply (map.apply (signedInput label side)))
    (reads_original_boundary rules model label)
  have keeps := congrArg (fun move => move.val.apply ((rawBoundary (rules label) model).val.apply (signedInput label side)))
    free.readsSeed
  exact original.trans (keeps.trans (congrArg free.seed.val.apply (reads_boundary label side)))

section Supported

private abbrev query (label : Label) := clock (J := Slots label) (K := Clock.{0})
private abbrev profile (label : Label) := tableParameter (A := Index.{0}) (query label) body slots

private def recipe (label : Label) : Generated (theories label).input :=
  .tabulate (query label) slots (.parameter .carrier _)

private def arityChart (label : Label) : ArityChart (rules label) model (profile label) :=
  ⟨(charts label).cells, (charts label).result, rfl⟩

private theorem guard_reads (label : Label) :
    (guardIso (rules label) model (profile label) (arityChart label)).forward = (charts label).guards.forward :=
  Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point) (charts label).onGuard)

/-- Reuse exactly the original compiled rules and their independent
    first-stage charts at both table widths. -/
def generated (label : Label) : GeneratedRule (rules label) model where
  input := (theories label).input
  arity := recipe label
  parameter := profile label
  chart := arityChart label
  boundary := (theories label).boundary
  natural := @(theories label).boundary_natural
  reads := (charts label).onBoundary.trans
    (congrArg (fun map => map.thenMap ((theories label).boundary (rawSeed (entry := entry) model)).val)
      (guard_reads label).symm)

private def tag (label : Label) (d : Nat) (slot : (Discrete (Slots label)).At d) : Nat := slot.down.val

private theorem tag_injective (label : Label) (d : Nat) : Function.Injective (tag label d) :=
  fun _ _ same => congrArg ULift.up (Fin.ext same)

/-- The common probe code records each original finite slot, rank and
    substitution, for both table widths. -/
theorem supported (label : Label) : Supported Support (generated label).arity :=
  ⟨fun parameter => ⟨project_probe_embeds (tag label) (tag_injective label) parameter,
    project_relation_embeds (tag label) (tag_injective label) parameter⟩, True.intro⟩

private abbrev onSupport := completedStage rules generated supported

abbrev supportedFree := SignatureNativeIndexedCompiledInitiality.free rules model
  (SignatureNativeIndexedGeneratedTower.theories rules generated)
  (SignatureNativeIndexedGeneratedTower.charts rules generated) onSupport

/-- Obtain the marked initial object directly through the generated
    support compiler on the original two rules. -/
def supportedInitial (test : Tests.{0}) :=
  SignatureNativeIndexedCompiledInitiality.testInitial rules model generated supported test

/-- The support construction and the earlier finite completion agree
    under the original compiled attachment. -/
def canonicalComparison : Iso free.algebra.carrier.total supportedFree.algebra.carrier.total :=
  finished.iso onSupport

theorem comparison_seed : free.seed.val.thenMap canonicalComparison.forward = supportedFree.seed.val :=
  finished.compare_before onSupport

theorem comparison_attachment :
    free.attachment.val.thenMap canonicalComparison.forward = supportedFree.attachment.val :=
  congrArg (chart rules model theories charts).enter.val.thenMap (finished.compare_after onSupport)

theorem supported_reads_signed_cell (label : Label) (side : Bool) :
    supportedFree.attachment.val.apply ((originalCell rules model label).val.apply
      ((rawInclusion (rules label) model).val.apply (signedInput label side))) =
      supportedFree.seed.val.apply (vertex false) := by
  have original := congrArg (fun map => supportedFree.attachment.val.apply (map.apply (signedInput label side)))
    (reads_original_boundary rules model label)
  have keeps := congrArg (fun move => move.val.apply ((rawBoundary (rules label) model).val.apply (signedInput label side)))
    supportedFree.readsSeed
  exact original.trans (keeps.trans (congrArg supportedFree.seed.val.apply (reads_boundary label side)))

end Supported

end
end NatCubical.Glue.Sections.SignatureNativeMixedCompiledTableInitiality
