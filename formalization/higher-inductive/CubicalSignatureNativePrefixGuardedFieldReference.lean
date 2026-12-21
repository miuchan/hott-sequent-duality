import CubicalSignatureNativePrefixMemberIdentityTerminal
import CubicalSignaturePositiveApplicationRecheck
import CubicalSignatureNativePrefixCheckedEndpointBoundaries

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedFieldReference

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpoints (weakenEndpoint weakenMotions weakenNaming weakenEndpointSupport constructor_over)
open SignatureNativePrefixGuardedEndpointSource
  (Boundary Declaration next bind formed freshCode fresh freshBound fresh_bound fresh_erase fresh_reads freshValue forgetSlot)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember member_reads_of_payload)
open SignatureNativePrefixMemberIdentityTerminal (ThinAlong terminalThin)
open SignatureLexicalChartReindex (observeMember)
open SignaturePositiveApplicationRecheck (observed_conversion)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {slot : Nat} {code : Meaning host site (.variable slot)} {motion : Motions code.endpoint}
  {boundary : Boundary code motion} (decl : Declaration code motion boundary)

private abbrev target := next decl
private abbrev atField := bind decl

private theorem selectedCode : ∃ term, RawTerm.code host (SignatureNativePrefixGuardedEndpointSource.finish code)
    (.variable (slot + 1)) = some term ∧ term.name = freshCode code :=
  (ScopeWeakening.bind scope (formed code)).variable_code code.checked

private abbrev writtenCode := Classical.choose (selectedCode (code := code))

private theorem written_name : (writtenCode (code := code)).name = freshCode code :=
  (Classical.choose_spec (selectedCode (code := code))).2

private abbrev original := weakenEndpoint boundary.rule decl.naming code.endpoint

private theorem names (X : (target decl).models.Obj) :
    ((original decl).family X).classify = ((atField decl).chart X).thenMap (writtenCode (code := code)).name :=
  (Russell.classify_decodeFibrant _).trans
    ((congrArg (fun look => look.thenMap code.code.name) (forgetSlot decl |>.chart X)).symm.trans
      (congrArg ((atField decl).chart X).thenMap (written_name (code := code)).symm))

/-- In the new field's scope the preceding type variable is read at its
    actual shifted address. Its action reads the original family on the
    model remembered under the new field. -/
def retained : Meaning host (atField decl) (.variable (slot + 1)) :=
  ⟨writtenCode, (Classical.choose_spec (selectedCode (code := code))).1,
    Action.ofEndpoint (atField decl) (original decl) (names decl)⟩

theorem retained_name : (retained decl).code.name = freshCode code := written_name

/-- The selected retained display is the original endpoint after forgetting
    the installed constructor, with its actual chosen family arrows. -/
theorem retained_exact : (retained decl).endpoint = original decl :=
  Action.ofEndpoint_exact (atField decl) (original decl) (names decl)

theorem retained_family (X : (target decl).models.Obj) :
    (retained decl).endpoint.family X = code.endpoint.family X.old :=
  congrArg (fun entry => entry.family X) (retained_exact decl)

private structure SectionData {S : Shape (target decl).paths} (entry : Endpoint S) where
  motion : Motions entry
  naming : Naming entry motion
  value : Morphism S (total entry motion)
  over : value.thenMap (projection entry motion) = Morphism.id S

private def selectedValue : SectionData decl (original decl) where
  motion := weakenMotions boundary.rule decl.naming motion
  naming := weakenNaming boundary.rule decl.naming decl.naming
  value := freshValue decl
  over := constructor_over boundary.rule decl.naming

private def data : SectionData decl (retained decl).endpoint :=
  (retained_exact decl).symm ▸ selectedValue decl

private theorem transport_value {S : Shape (target decl).paths} {entry entry' : Endpoint S}
    (same : entry = entry') (original : SectionData decl entry) (X : (target decl).models.Obj) :
    let moved : SectionData decl entry' := same ▸ original
    moved.value.map X = (original.value.map X).thenMap
      (SignatureNativePrefixCodeLineEndpointPaths.readSame (congrArg (fun E => E.family X) same).symm) := by
  cases same
  rfl

abbrev retainedMotion := (data decl).motion

private theorem transport_motion {S : Shape (target decl).paths} {entry entry' : Endpoint S}
    (same : entry = entry') (original : SectionData decl entry) :
    (same ▸ original : SectionData decl entry').motion = (same ▸ original.motion : Motions entry') := by
  cases same
  rfl

theorem retainedMotion_exact :
    retainedMotion decl = ((retained_exact decl).symm ▸ weakenMotions boundary.rule decl.naming motion) :=
  transport_motion decl (retained_exact decl).symm (selectedValue decl)

def retainedNaming : Naming (retained decl).endpoint (retainedMotion decl) :=
  (data decl).naming

/-- The same chosen matching cones support the shifted read of the
    original declared family. -/
def retainedSupport : EndpointSupport (target decl) (retained decl).endpoint :=
  (retained_exact decl).symm ▸ weakenEndpointSupport boundary.rule decl.naming decl.fibres
    (P.generated_supported site.generated) decl.support decl.support

private theorem transport_observation {S : Shape (target decl).paths} {entry entry' : Endpoint S}
    (same : entry = entry') (selected : SectionData decl entry) (X : (target decl).models.Obj) :
    let moved : SectionData decl entry' := same ▸ selected
    (moved.value.map X).thenMap (Russell.classifyTotal (entry'.family X)).value =
      (selected.value.map X).thenMap (Russell.classifyTotal (entry.family X)).value := by
  cases same
  rfl

private theorem observes (X : (target decl).models.Obj) :
    (((data decl).value.map X).thenMap (Russell.classifyTotal ((retained decl).endpoint.family X)).value) =
      ((atField decl).chart X).thenMap (observeMember (fresh code)) :=
  (transport_observation decl (retained_exact decl).symm (selectedValue decl) X).trans (fresh_reads decl X).symm

/-- Read the actual fresh slot before conversion, for use by a written
    face checker that will perform the original host conversion itself. -/
def freshRead : SignatureNativePrefixCheckedEndpointBoundaries.ValueRead (retainedMotion decl) host (atField decl) (.variable 0) where
  lexical := freshBound code
  checked := fresh_bound code
  code := freshCode code
  member := fresh code
  erased := fresh_erase code
  native := (data decl).value
  observes X := (observes decl X).symm

theorem freshRead_section : (freshRead decl).index = Morphism.id (atField decl).input := (data decl).over

variable (accepted : host.identity.converts (freshCode code) (freshCode code))

include accepted in
private theorem conversion : ∃ picked : MemberAt (retained decl).code.name,
    host.identity.member (fresh code) = some picked :=
  (host.identity.member_exists (fresh code)).2 <| (written_name (code := code)).symm ▸ accepted

/-- The actual new variable can serve as either operand of a following
    identity declaration. The checker performs the original conversion,
    whose soundness transports the whole Russell observation. -/
def selected : SelectedMember (retained decl) (retainedMotion decl) (.variable 0) where
  inferred := freshBound code
  checked := fresh_bound code
  member := Classical.choose (conversion decl accepted)
  selected := by
    unfold Host.atMember
    rw [fresh_erase code]
    exact Classical.choose_spec (conversion decl accepted)
  value := (data decl).value
  sectionAt := (data decl).over
  reads := member_reads_of_payload (retained decl) (retainedMotion decl) _ (data decl).value (data decl).over
    (fun X => (observes decl X).trans
      (congrArg ((atField decl).chart X).thenMap
        (observed_conversion host.identity (Classical.choose_spec (conversion decl accepted))).symm))

theorem selected_value (X : (target decl).models.Obj) :
    ((selected decl accepted).value.map X) = X.value.thenMap
      (SignatureNativePrefixCodeLineEndpointPaths.readSame (retained_family decl X)) :=
  transport_value decl (retained_exact decl).symm (selectedValue decl) X

theorem retainedThin :
    ThinAlong ((retained decl).endpoint.family (target decl).terminal.obj).family.projection
      (Map.identityMap ((atField decl).input.space (target decl).terminal.obj)) :=
  (retained_exact decl).symm ▸ terminalThin boundary.rule P.terminal.obj decl.fibres

end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedFieldReference
