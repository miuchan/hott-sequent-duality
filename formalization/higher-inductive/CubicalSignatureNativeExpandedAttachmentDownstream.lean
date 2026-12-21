import CubicalSignatureNativeExpandedAttachmentSite
import CubicalSignatureNativeRawReflexivity

namespace NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentDownstream

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType checkSignature)
open SignatureSurface (MemberAt)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativeCheckedGuardedTelescope (CheckedHead installed)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember member_reads_of_payload)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativeExpandedAttachmentSite
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v

noncomputable section

section Transport

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
  {E F : Endpoint site.input} (same : E = F) (motion : Motions E)
  (value : Morphism site.input (total E motion))

private def transfer : Morphism site.input (total F (same ▸ motion)) := by
  cases same
  exact value

private theorem transfer_projection :
    (transfer same motion value).thenMap (projection F (same ▸ motion)) =
      value.thenMap (projection E motion) := by
  cases same
  rfl

private theorem transfer_observation (X : P.models.Obj) :
    ((transfer same motion value).map X).thenMap (Russell.classifyTotal (F.family X)).value =
      (value.map X).thenMap (Russell.classifyTotal (E.family X)).value := by
  cases same
  rfl

end Transport

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)

private abbrev writtenCode := expandedMeaning head
private abbrev motion := expandedMeaning_motion head

private def selectedValue : Morphism (memberSite head).input (total (writtenCode head).endpoint (motion head)) :=
  transfer (site := memberSite head) (expandedMeaning_exact head).symm (expandedMotion head) (actualMember head)

private theorem selected_over : (selectedValue head).thenMap (projection (writtenCode head).endpoint (motion head)) =
    Morphism.id (memberSite head).input :=
  (transfer_projection (site := memberSite head) (expandedMeaning_exact head).symm (expandedMotion head) (actualMember head)).trans
    (actualMember_over head)

/-- The downstream reader of the fresh slot comes from the actual
    selected constructor and the exact expanded lexical observation. -/
def freshRead : ValueRead (motion head) host (memberSite head) (.variable 0) where
  lexical := freshValue head
  checked := member_checked head
  code := memberCode head
  member := lexicalMember head
  erased := member_erased head
  native := selectedValue head
  observes X := (member_observation head X).trans
    (transfer_observation (site := memberSite head) (expandedMeaning_exact head).symm (expandedMotion head) (actualMember head) X).symm

def freshSection : SectionRead (writtenCode head) (motion head) (.variable 0) :=
  ⟨freshRead head, selected_over head⟩

/-- Only the equality conversion of the same newly written code is
    needed to use the selected point as a downstream operand. -/
abbrev Reflexive (host : Host.{u}) :=
  ∀ {Γ : Context.{u}} (name : Map Γ russellUniverse.{u}), host.identity.converts name name

variable (reflexive : Reflexive host)

private def selectedLexical : MemberAt (writtenCode head).code.name :=
  (member_code head).symm ▸ lexicalMember head

include reflexive in
private theorem selects_lexical :
    host.atMember (writtenCode head).code (freshValue head) = some (selectedLexical head) := by
  unfold Host.atMember
  rw [member_erased]
  change host.identity.member (lexicalMember head) = some (selectedLexical head)
  have equal : memberCode head = (writtenCode head).code.name := (member_code head).symm
  have converts : host.identity.converts (memberCode head) (writtenCode head).code.name :=
    equal ▸ reflexive (memberCode head)
  exact (host.identity.member_eq_some (lexicalMember head) (selectedLexical head)).mpr ⟨converts, rfl⟩

/-- The selected member at address zero has its actual checker
    conversion and the full typed section in the expanded display. -/
def selectedMember : SelectedMember (writtenCode head) (motion head) (.variable 0) where
  inferred := freshValue head
  checked := member_checked head
  member := selectedLexical head
  selected := selects_lexical head reflexive
  value := selectedValue head
  sectionAt := selected_over head
  reads := member_reads_of_payload (writtenCode head) (motion head) (selectedLexical head)
    (selectedValue head) (selected_over head) fun X =>
      ((freshRead head).converted (declared := (writtenCode head).code) (selects_lexical head reflexive) X).symm

abbrev identitySource : RawTerm := .memberIdentity (.variable 1) (.variable 0) (.variable 0)

/-- The downstream identity type is built by the native checker
    from both actual observations of the newly installed point. -/
def identityCode :=
  SignatureNativeRawMemberIdentity.read (writtenCode head) (motion head)
    (selectedMember head reflexive) (selectedMember head reflexive)

abbrev identityForm := TypeForm.decoded (identityCode head reflexive).tree.evaluate.code

theorem declaration_checked :
    RawType.elaborate host (memberScope head) (.decode identitySource) = some (identityForm head reflexive) :=
  SignatureKaposiKovacsDisplayedProductRecursion.Recipe.source_replay
    (.decoded (identityCode head reflexive).tree.checked)

/-- Check the whole downstream declaration in the actual expanded
    continuation. The original checker binds the precise selected identity. -/
theorem downstream_checked :
    checkSignature host (memberScope head) [.decode identitySource] =
      some ((memberScope head).bind (identityForm head reflexive)) := by
  rw [checkSignature, declaration_checked head reflexive]
  rfl

/-- The original terminal scope checks the expanded profile as
    two genuine lexical binders followed by the downstream identity. -/
theorem expanded_signature_checked :
    checkSignature host head.terminalScope
      [.typeUniverse, .decode (.variable 0), .decode identitySource] =
        some ((memberScope head).bind (identityForm head reflexive)) := by
  change checkSignature host (codeScope head) [.decode (.variable 0), .decode identitySource] = _
  have reads : RawType.elaborate host (codeScope head) (.decode (.variable 0)) = some (memberType head) :=
    SignatureKaposiKovacsDisplayedProductRecursion.Recipe.source_replay (.decoded (code_checked head))
  rw [checkSignature, reads]
  exact downstream_checked head reflexive

/-- Its literal reflexivity term is interpreted with the actual whole
    relative path at the selected member, including both endpoints. -/
def reflexivityValue :=
  SignatureNativeRawReflexivity.interpreted (writtenCode head) (motion head) (selectedMember head reflexive)

theorem reflexivity_checked :
    RawTerm.elaborate host (memberScope head) (.memberRefl (.variable 1) (.variable 0)) =
      some (reflexivityValue head reflexive).value.lexical :=
  (reflexivityValue head reflexive).value.checked

end
end NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentDownstream
