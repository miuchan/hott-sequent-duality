import CubicalSignatureNativeExpandedAttachmentSite
import CubicalSignatureNativeRawCodeFrontend

namespace NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentSlots

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawType RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead installed)
open SignatureNativeExpandedAttachmentSite
  (codeScope memberType memberScope memberSite expandedMeaning expandedMeaning_motion previousEntry previous_code_reads)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeRawCodeFrontend (Read CodeSlots)

universe u v

noncomputable section
set_option maxHeartbeats 1100000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : SignatureKaposiKovacsSyntax.Scope.{u}}
  {site : Site P.paths scope} {written : RawType} {formed : TypeForm scope.total}
  (head : CheckedHead.{u,v} host site written formed)
  {slot : Nat} (previous : Read host head.terminalSite (.variable slot))

private theorem previousLookup :
    ∃ value, head.terminalScope.locals[slot]? = some value ∧
      value.eraseCore = some (.code previous.tree.evaluate.code) :=
  Option.bind_eq_some_iff.mp (code_iff_erase.mp previous.tree.checked)

private def originalEntry : CodeEntry head.terminalScope slot :=
  ⟨Classical.choose (previousLookup head previous), (Classical.choose_spec (previousLookup head previous)).1,
    previous.tree.evaluate.code, (Classical.choose_spec (previousLookup head previous)).2⟩

private def retainedEndpoint : Endpoint (memberSite head).input where
  family model := previous.tree.evaluate.endpoint.family model.old
  change f := previous.tree.evaluate.endpoint.change f.old
  map_id model := previous.tree.evaluate.endpoint.map_id model.old
  map_comp f g := previous.tree.evaluate.endpoint.map_comp f.old g.old

private theorem retainedName (model : (installed head).models.Obj) :
    ((retainedEndpoint head previous).family model).classify =
      ((memberSite head).chart model).thenMap (previousEntry head (originalEntry head previous)).code.name :=
  (congrArg Fibrant.classify (previous.tree.evaluate.decodes model.old)).trans
    ((Russell.classify_decodeFibrant _).trans (previous_code_reads head (originalEntry head previous) model).symm)

private def retainedMeaning : Meaning host (memberSite head) (.variable ((slot+1)+1)) :=
  ⟨(previousEntry head (originalEntry head previous)).code, (previousEntry head (originalEntry head previous)).read host,
    Action.ofEndpoint (memberSite head) (retainedEndpoint head previous) (retainedName head previous)⟩

private def retainedMotions : Motions (retainedMeaning head previous).endpoint := by
  let before := previous.tree.motions previous.leaves
  have exactEndpoint : (retainedMeaning head previous).endpoint = retainedEndpoint head previous :=
    Action.ofEndpoint_exact (memberSite head) (retainedEndpoint head previous) (retainedName head previous)
  exact exactEndpoint.symm ▸ {
    value f := before.value f.old
    projects f := before.projects f.old
    lower f := before.lower f.old
    upper f := before.upper f.old
    graph f := before.graph f.old }

/-- Retain a previously interpreted code under the two actual binders
    of the installed attachment, with the same displayed motion. -/
def retain : Read host (memberSite head) (.variable ((slot+1)+1)) :=
  Read.known (retainedMeaning head previous) (retainedMotions head previous)

variable (earlier : CodeSlots host head.terminalSite)

/-- Seed the actual native resolver with the attached universe at slot
    one and the older code table shifted below the new constructor. -/
def slots : CodeSlots host (memberSite head) where
  variableAt
    | 0 => none
    | 1 => some (Read.known (expandedMeaning head) (expandedMeaning_motion head))
    | slot + 2 => (earlier.variableAt slot).map (retain head)

theorem complete (covers : earlier.Complete) : (slots head earlier).Complete := by
  intro index code accepted
  cases index with
  | zero => cases accepted
  | succ index =>
    cases index with
    | zero => exact ⟨_, rfl⟩
    | succ slot =>
      obtain ⟨_, afterCode⟩ := CodeSlots.code_before (ScopeWeakening.bind (codeScope head) (memberType head)) accepted
      obtain ⟨_, beforeCode⟩ := CodeSlots.code_before (ScopeWeakening.bind head.terminalScope .universeType) afterCode
      obtain ⟨_, prior⟩ := covers beforeCode
      exact ⟨_, congrArg (Option.map (retain head)) prior⟩

end
end NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentSlots
