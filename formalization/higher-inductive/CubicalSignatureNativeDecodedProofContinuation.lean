import CubicalSignatureNativeExpandedAttachmentDownstream
import CubicalSignatureKaposiKovacsMemberIdentityReplay
import CubicalSignatureNativeRawReflexivity

namespace NatCubical.Glue.Sections.SignatureNativeDecodedProofContinuation

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixGuardedEndpointSource
  (Boundary Declaration next bind finish forgetSlot freshCode fresh freshBound fresh_bound fresh_erase fresh_reads freshValue)
open SignatureNativePrefixGuardedEndpoints (weakenEndpoint weakenMotions weakenNaming weakenEndpointSupport constructor_over)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember member_reads_of_payload meaning)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureNativePrefixMemberIdentityTerminal (ThinAlong terminalThin)
open SignatureNativeRawMemberIdentity (represented SectionRead)
open SignatureNativeRawTapeCompiler (Represented Head)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureKaposiKovacsMemberIdentityReplay (CodeReplay)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u
noncomputable section
set_option maxHeartbeats 850000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawTerm} {code : Meaning host site written} {motion : Motions code.endpoint}
  {boundary : Boundary code motion} (decl : Declaration code motion boundary)
  {shifted : RawTerm}
  (replay : CodeReplay (old := scope) (next := finish code) host host
    (SignatureKaposiKovacsDisplayedTelescope.baseProjection (SignatureNativePrefixGuardedEndpointSource.formed code))
    written shifted)

private abbrev source := weakenEndpoint boundary.rule decl.naming code.endpoint

include replay in
private theorem checkedCode : ∃ found : Term (finish code).total russellUniverse.{u},
    RawTerm.code host (finish code) shifted = some found ∧ found.name = freshCode code :=
  replay code.code code.checked

private abbrev selectedCode := Classical.choose (checkedCode replay)

private theorem lexical_name : (selectedCode replay).name = freshCode code :=
  (Classical.choose_spec (checkedCode replay)).2

private theorem names (X : (next decl).models.Obj) :
    ((source decl).family X).classify = ((bind decl).chart X).thenMap (selectedCode replay).name :=
  (Russell.classify_decodeFibrant _).trans
    ((congrArg (fun location => location.thenMap code.code.name) ((forgetSlot decl).chart X)).symm.trans
      (congrArg ((bind decl).chart X).thenMap (lexical_name replay).symm))

/-- The rechecked code denotes the exact earlier family on the model
    remembered by the installed field. It performs no new family choice. -/
def retained : Meaning host (bind decl) shifted :=
  ⟨selectedCode replay, (Classical.choose_spec (checkedCode replay)).1,
    Action.ofEndpoint (bind decl) (source decl) (names decl replay)⟩

theorem retained_exact : (retained decl replay).endpoint = source decl :=
  Action.ofEndpoint_exact (bind decl) (source decl) (names decl replay)

private structure SectionAt (E : Endpoint (bind decl).input) where
  moves : Motions E
  names : Naming E moves
  value : Morphism (bind decl).input (total E moves)
  index : value.thenMap (projection E moves) = Morphism.id (bind decl).input

private def original : SectionAt decl (source decl) where
  moves := weakenMotions boundary.rule decl.naming motion
  names := weakenNaming boundary.rule decl.naming decl.naming
  value := freshValue decl
  index := constructor_over boundary.rule decl.naming

private def retainedSection : SectionAt decl (retained decl replay).endpoint :=
  (retained_exact decl replay).symm ▸ original decl

abbrev retainedMotion := (retainedSection decl replay).moves

private theorem transported_motion {entry next : Endpoint (bind decl).input} (same : entry = next)
    (data : SectionAt decl entry) : HEq ((same ▸ data : SectionAt decl next).moves) data.moves := by
  cases same
  rfl

/-- The fresh member's replay has the original weakened whole motion,
transported only by the exact equality of the retained endpoint. -/
theorem retainedMotion_reads : HEq (retainedMotion decl replay) (weakenMotions boundary.rule decl.naming motion) :=
  transported_motion decl (retained_exact decl replay).symm (original decl)

def retainedNaming : Naming (retained decl replay).endpoint (retainedMotion decl replay) :=
  (retainedSection decl replay).names

def retainedSupport : EndpointSupport (next decl) (retained decl replay).endpoint :=
  (retained_exact decl replay).symm ▸ weakenEndpointSupport boundary.rule decl.naming decl.fibres
    (P.generated_supported site.generated) decl.support decl.support

theorem retainedThin :
    ThinAlong ((retained decl replay).endpoint.family (next decl).terminal.obj).family.projection
      (Map.identityMap ((bind decl).input.space (next decl).terminal.obj)) :=
  (retained_exact decl replay).symm ▸ terminalThin boundary.rule P.terminal.obj decl.fibres

private theorem section_observation {E F : Endpoint (bind decl).input}
    (same : E = F) (data : SectionAt decl E) (X : (next decl).models.Obj) :
    let carried : SectionAt decl F := same ▸ data
    (carried.value.map X).thenMap (Russell.classifyTotal (F.family X)).value =
      (data.value.map X).thenMap (Russell.classifyTotal (E.family X)).value := by
  cases same
  rfl

/-- Raw variable zero observes the entire actually installed field in
    the rechecked code. The older scope is retained by `bind_old`. -/
def freshRead : ValueRead (retainedMotion decl replay) host (bind decl) (.variable 0) where
  lexical := freshBound code
  checked := fresh_bound code
  code := freshCode code
  member := fresh code
  erased := fresh_erase code
  native := (retainedSection decl replay).value
  observes X := (fresh_reads decl X).trans
    (section_observation decl (retained_exact decl replay).symm (original decl) X).symm

abbrev freshSection : SectionRead (retained decl replay) (retainedMotion decl replay) (.variable 0) :=
  ⟨freshRead decl replay, (retainedSection decl replay).index⟩

variable (reflexive : Reflexive host)

include reflexive in
private theorem conversion : ∃ point : MemberAt (retained decl replay).code.name,
    host.identity.member (fresh code) = some point :=
  (host.identity.member_exists (fresh code)).2
    ((lexical_name replay).symm ▸ reflexive (freshCode code))

/-- The subsequent operand is the original installed proof, selected
    by the same host conversion as the raw checker. -/
def selected : SelectedMember (retained decl replay) (retainedMotion decl replay) (.variable 0) where
  inferred := freshBound code
  checked := fresh_bound code
  member := Classical.choose (conversion decl replay reflexive)
  selected := by
    unfold Host.atMember
    rw [fresh_erase code]
    exact Classical.choose_spec (conversion decl replay reflexive)
  value := (retainedSection decl replay).value
  sectionAt := (retainedSection decl replay).index
  reads := member_reads_of_payload (retained decl replay) (retainedMotion decl replay) _ _
    (retainedSection decl replay).index
    (fun X => by
      have accepted : host.atMember (retained decl replay).code (freshBound code) =
          some (Classical.choose (conversion decl replay reflexive)) := by
        unfold Host.atMember
        rw [fresh_erase code]
        exact Classical.choose_spec (conversion decl replay reflexive)
      exact ((freshRead decl replay).converted accepted X).symm)

abbrev writtenIdentity (shifted : RawTerm) := RawTerm.memberIdentity shifted (.variable 0) (.variable 0)

private abbrev checkedPoint := selected decl replay reflexive
private abbrev output :=
  meaning (retained decl replay) (retainedMotion decl replay) (checkedPoint decl replay reflexive) (checkedPoint decl replay reflexive)
private abbrev outputMotion :=
  (meaningPaths (retained decl replay) (retainedMotion decl replay) (checkedPoint decl replay reflexive)
    (checkedPoint decl replay reflexive) (retainedNaming decl replay)).1

/-- Form the next raw identity in the actual native prefix using the
    newly bound original field as its two operands. -/
def representedIdentity : Represented host (bind decl) (writtenIdentity shifted) :=
  represented (retained decl replay) (retainedMotion decl replay) (checkedPoint decl replay reflexive)
    (checkedPoint decl replay reflexive) (retainedNaming decl replay) (retainedSupport decl replay)
    (retainedThin decl replay) (Boundary.unconstrained (output decl replay reflexive) (outputMotion decl replay reflexive))

abbrev head : Head host (bind decl) (.decode (writtenIdentity shifted)) :=
  .represented (representedIdentity decl replay reflexive)

private abbrev reflected :=
  SignatureNativeRawReflexivity.interpreted (retained decl replay) (retainedMotion decl replay)
    (checkedPoint decl replay reflexive)

/-- The actual installed field's full reflexivity gives a second model
    over every original model of the preceding field. -/
def atReflexivity (X : (next decl).models.Obj) : ((head decl replay reflexive).next).models.Obj where
  old := X
  value := (reflected decl replay reflexive).value.native.map X
  over := congrArg (fun map : Morphism (bind decl).input (bind decl).input => map.map X)
    (reflected decl replay reflexive).sectionAt
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

theorem reflects_old (X : (next decl).models.Obj) :
    (atReflexivity decl replay reflexive X).old = X := rfl

/-- The final lexical chart reads the whole reflexivity proof, with
    its underlying earlier chosen field intact. -/
theorem reads_reflexivity (X : (next decl).models.Obj) :
    (((head decl replay reflexive).bound.chart (atReflexivity decl replay reflexive X)).thenMap
      (observeMember (fresh (output decl replay reflexive)))) =
    ((bind decl).chart X).thenMap (observeMember (reflected decl replay reflexive).value.member) :=
  (fresh_reads (representedIdentity decl replay reflexive).declaration (atReflexivity decl replay reflexive X)).trans
    ((reflected decl replay reflexive).value.observes X).symm

end
end NatCubical.Glue.Sections.SignatureNativeDecodedProofContinuation
